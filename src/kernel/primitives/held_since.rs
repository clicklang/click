//! Since when the resources a state holds have covered what they cover now.
//!
//! A `separate` or `contains` fact about a resource whose footprint is read
//! from memory names a memory state ([`ResourceMoment`]). While such a
//! resource stays folded and held, owned or viewed, and owns every cell its
//! footprint is read from, no write can reach those cells, so it covers the same bytes in every
//! state of that stretch. All of them are described at its first state, and a
//! fact survives a write to anything else.
//!
//! A `with` scope lists the resource it opened beside its exposed body, which
//! a step can write. Such a resource covers the same bytes only until a step
//! writes anything but a local whose address is never taken, and starts again
//! when its scope closes, as after a `fold`. A scope that closes over exactly the
//! pieces it opened keeps the member's first state ([`ExposedBody`]), so arms
//! that each close one agree where they join. Any other fold whose body covers
//! what the opening exposed says so with facts ([`super::opened_extent`]).
//!
//! The record is extended one step at a time, only by the steps that call
//! [`ExecutionState::continue_held_since`], enter or leave a loop, or join.
//! It names the memory and program point it was last extended to, so a state
//! reached in any other way has no record and describes everything in its
//! current memory: a missing extension loses facts and never keeps a false
//! one.
use super::opened_extent::{OpenedExtent, OpenedKey};
use super::program_point::{PathLink, ProgramPointId};
use super::{
    CompositeResourceDefinition, ExecutionState, MemoryDerivation, ProgramPoint, Resource,
    ResourceContext, ResourceFact, ResourceMoment, ResourceOccurrenceId, SharedMemory, SpecPoint,
    block_is_never_address_taken_local, intern_memory_ref,
};
use crate::kernel::population_access::PopulationAccess;
use crate::persistent::PersistentMap;
use std::sync::Arc;

/// How long a resource has covered the same bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Stretch {
    /// The state it has covered them since, which descriptions name.
    first: ResourceMoment,
    /// The state its own body has not been written since. Later than `first`
    /// when a `with` scope wrote the body and gave back the same pieces: a part
    /// of the resource can have changed there, though the whole did not.
    unwritten: ResourceMoment,
}

impl Stretch {
    fn starting_at(now: &ResourceMoment) -> Self {
        Self {
            first: now.clone(),
            unwritten: now.clone(),
        }
    }
}

#[derive(Clone, Debug)]
pub(in crate::kernel) struct HeldSince {
    /// The first state of every occurrence in `seen` that `produced` does not
    /// list.
    base: Stretch,
    /// The first states of the occurrences folded or produced since.
    produced: PersistentMap<ResourceOccurrenceId, Stretch>,
    /// What the state held when the record was last extended.
    seen: ResourceContext,
    /// The memory and point the record was last extended to. A proof-only view
    /// of that memory replaces it.
    reached: (SharedMemory, Option<ProgramPointId>),
    /// The state the record was last extended to, as a program point names it.
    here: ResourceMoment,
    /// The memory the last step to change what a resource can cover left.
    /// `reached` can name a proof-only view of it, or one that differs in
    /// locals whose address is never taken.
    written: SharedMemory,
    /// The scopes open when the record was last extended.
    scopes: PopulationAccess,
    /// The members `scopes` holds open, with `written` where each was opened.
    open: PersistentMap<Resource, SharedMemory>,
    /// In a loop body, the record of what the loop leaves with the enclosing
    /// frame, which the body cannot open or write.
    withheld: Option<Arc<HeldSince>>,
    /// What each resource opened on this path covered when it was last opened.
    opened: PersistentMap<OpenedKey, Arc<OpenedExtent>>,
}

impl HeldSince {
    fn starting_at(state: &ExecutionState) -> Self {
        let base = ResourceMoment::current(state);
        let mut started = Self {
            reached: ResourceMoment::place_of(state),
            here: base.clone(),
            written: base.memory.clone(),
            produced: PersistentMap::default(),
            seen: state.resources().clone(),
            scopes: PopulationAccess::default(),
            open: PersistentMap::default(),
            withheld: None,
            opened: PersistentMap::default(),
            base: Stretch::starting_at(&base),
        };
        started.see_scopes(&state.population_access, &base);
        started
    }

    /// Extend the record to `state`, which `now` names.
    fn reach(&mut self, state: &ExecutionState, now: &ResourceMoment) {
        let place = ResourceMoment::place_of(state);
        if place.0 != self.reached.0 && !writes_only_private_locals(&self.reached.0, &place.0) {
            self.written = place.0.clone();
        }
        self.reached = place;
        self.here = now.clone();
    }

    /// The first state of the stretch `resource` has been held for. A
    /// constant number of indexed lookups per enclosing loop.
    fn first_state(&self, resource: &Resource) -> Option<&ResourceMoment> {
        Some(&self.stretch(resource)?.first)
    }

    fn stretch(&self, resource: &Resource) -> Option<&Stretch> {
        self.stretch_in(resource, &self.written)
    }

    /// As `stretch`, where memory is now `written`: a loop's body changes
    /// it while the enclosing frame's record stays as it was.
    fn stretch_in(&self, resource: &Resource, written: &SharedMemory) -> Option<&Stretch> {
        crate::instrumentation::record_deterministic_work(1);
        let Some(occurrence) = self.seen.holding_occurrence(resource) else {
            return self.withheld.as_ref()?.stretch_in(resource, written);
        };
        // The body of an open member can have been written. One opened from a
        // view cannot.
        if !self.open.is_empty()
            && self
                .open
                .get(resource)
                .is_some_and(|opened| opened != written)
            && self.seen.owned_fact_for_occurrence(occurrence).is_some()
        {
            return None;
        }
        Some(self.produced.get(&occurrence).unwrap_or(&self.base))
    }

    /// Take `scopes` as what is open at `now`, whose memory this record has
    /// reached. The cost is the scopes that opened or closed.
    fn see_scopes(&mut self, scopes: &PopulationAccess, now: &ResourceMoment) {
        let (closed, opened) = self.scopes.member_changes(scopes);
        for member in closed {
            if self.first_state(&member).is_none()
                && let Some(occurrence) = self.seen.holding_occurrence(&member)
            {
                self.produced.insert(occurrence, Stretch::starting_at(now));
            }
            self.open.remove(&member);
        }
        for member in opened {
            self.open.insert(member, self.written.clone());
        }
        self.scopes = scopes.clone();
    }

    fn shares_frame_with(&self, other: &Self) -> bool {
        self.base == other.base
            && match (&self.withheld, &other.withheld) {
                (None, None) => true,
                (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                _ => false,
            }
    }

    /// The occurrences two records with one base may give different first
    /// states.
    fn differences_from(&self, other: &Self) -> Vec<ResourceOccurrenceId> {
        self.produced
            .diff(&other.produced)
            .map(|(occurrence, _, _)| *occurrence)
            .chain(
                self.seen
                    .occurrence_changes(&other.seen)
                    .into_iter()
                    .map(|(occurrence, _)| occurrence),
            )
            .collect()
    }

    /// Take `resources` as what is held now. An occurrence `seen` lacks starts
    /// at `now`; when `same_memory`, one whose resource `seen` held was only
    /// opened and closed, and keeps its first state. The cost is the
    /// occurrences that differ.
    fn see(&mut self, resources: &ResourceContext, now: &ResourceMoment, same_memory: bool) {
        let mut started = Vec::new();
        let mut ended = Vec::new();
        for (occurrence, held) in self.seen.occurrence_changes(resources) {
            if !held {
                ended.push(occurrence);
                continue;
            }
            let Some(resource @ (Resource::Composite { .. } | Resource::Instance(_))) =
                resources.resource_of_occurrence(occurrence)
            else {
                continue;
            };
            let stretch = same_memory
                .then(|| self.stretch(resource).cloned())
                .flatten();
            started.push((
                occurrence,
                stretch.unwrap_or_else(|| Stretch::starting_at(now)),
            ));
        }
        for occurrence in ended {
            self.produced.remove(&occurrence);
        }
        for (occurrence, stretch) in started {
            self.produced.insert(occurrence, stretch);
        }
        self.seen = resources.clone();
    }
}

/// What opening a member's body exposed, and since when the member covered it.
#[derive(Clone)]
pub(in crate::kernel) struct ExposedBody {
    head: Resource,
    /// The stretch the member was held folded for.
    stretch: Stretch,
    /// Each exposed piece, with the first state of its own stretch.
    pieces: Arc<[(ResourceOccurrenceId, Resource, Option<ResourceMoment>)]>,
}

/// Whether the step from `before` to `after` changed only locals whose address
/// is never taken, which no resource covers or is read from. Reads the step's
/// own writes and gives up after a constant number.
fn writes_only_private_locals(before: &SharedMemory, after: &SharedMemory) -> bool {
    const STEP_WRITES: usize = 8;
    let mut memory = after.clone();
    for _ in 0..STEP_WRITES {
        crate::instrumentation::record_deterministic_work(1);
        let Some(derivation) = memory.derivation() else {
            return false;
        };
        let (base, block) = match derivation.as_ref() {
            MemoryDerivation::Store { base, pointer, .. }
            | MemoryDerivation::ObjectInitializationRecorded { base, pointer, .. } => {
                (base, Some(&pointer.base))
            }
            MemoryDerivation::BlockDeclared { base, block } => (base, Some(block)),
            // The same state in another form.
            MemoryDerivation::CellsForgotten { base } | MemoryDerivation::CellObserved { base } => {
                (base, None)
            }
            _ => return false,
        };
        if block.is_some_and(|block| !block_is_never_address_taken_local(block)) {
            return false;
        }
        if base == before {
            return true;
        }
        memory = base.clone();
    }
    false
}

impl ResourceMoment {
    /// The memory and point `state` stands at.
    pub(in crate::kernel) fn place_of(
        state: &ExecutionState,
    ) -> (SharedMemory, Option<ProgramPointId>) {
        (intern_memory_ref(state.memory()), state.program_point_id())
    }

    /// The moment that names `state`. A proof-only view of a point's state is
    /// named as that state, which descriptions made before the view name.
    pub(in crate::kernel) fn current(state: &ExecutionState) -> Self {
        Self::viewed_at(intern_memory_ref(state.memory()), state.memory_point())
    }

    fn viewed_at(memory: SharedMemory, point: PathLink) -> Self {
        Self {
            memory: point.state_viewed_as(memory),
            point,
            while_held: false,
        }
    }
}

/// A state as descriptions of resources name it: its memory and point, and
/// since when what it holds has been held.
#[derive(Clone)]
pub struct StateDescription {
    current: ResourceMoment,
    held: Option<Arc<HeldSince>>,
}

impl StateDescription {
    pub(super) fn current_memory(&self) -> &SharedMemory {
        &self.current.memory
    }

    /// The state at `point`, with no record of what is held there.
    pub(in crate::kernel) fn at_point(point: &ProgramPoint) -> Self {
        Self::with_record(point, None)
    }

    pub(in crate::kernel) fn with_record(point: &ProgramPoint, held: Option<&HeldRecord>) -> Self {
        let memory = point.seen_memory();
        let held = held.and_then(|held| held.0.clone()).filter(|record| {
            point.id().is_some() && record.reached == (memory.clone(), point.id())
        });
        Self::reached_by(held, || {
            ResourceMoment::viewed_at(memory, point.path_link().clone())
        })
    }

    /// The state `held` reached, or `plain` where there is no record. A
    /// proof-only view of a state is described as the state is.
    fn reached_by(held: Option<Arc<HeldSince>>, plain: impl FnOnce() -> ResourceMoment) -> Self {
        let current = held
            .as_ref()
            .map_or_else(plain, |record| record.here.clone());
        Self { current, held }
    }

    /// The moment a description of `resource` made in this state names.
    /// `while_held` says whether the resource owns every cell its footprint
    /// is read from.
    pub(in crate::kernel) fn moment_of(
        &self,
        resource: &Resource,
        while_held: bool,
    ) -> ResourceMoment {
        // A resource read through cells it does not own can change while held.
        let first = self
            .held
            .as_ref()
            .filter(|_| while_held)
            .and_then(|record| record.first_state(resource));
        ResourceMoment {
            while_held,
            ..first.unwrap_or(&self.current).clone()
        }
    }

    /// `part`, described in this state, as the state `holder`'s body has not
    /// been written since describes it. `None` when `holder` has not been held
    /// folded since then, or when either reads its extent from a cell it does
    /// not own.
    pub(in crate::kernel) fn part_since_unwritten(
        &self,
        holder: &Resource,
        part: &Resource,
    ) -> Option<Resource> {
        let described = holder.moment()?;
        let now = part.moment()?;
        let stretch = self.held.as_ref()?.stretch(&holder.undescribed())?;
        (described.while_held
            && now.while_held
            && now.memory == self.current.memory
            && described.memory == stretch.first.memory)
            .then(|| {
                part.with_moment(Some(ResourceMoment {
                    while_held: true,
                    ..stretch.unwritten.clone()
                }))
            })
    }

    /// Whether `resource`, described in `moment`, covers what it covers in
    /// this state.
    fn is_described_by(&self, resource: &Resource, moment: &ResourceMoment) -> bool {
        moment.memory == self.current.memory
            || (moment.while_held && self.moment_of(resource, true) == *moment)
    }
}

/// A state's record, kept beside a specification that names the state. It is
/// not part of the specification's identity: it only selects which of several
/// states with the same footprint a description names.
#[derive(Clone, Default)]
pub struct HeldRecord(Option<Arc<HeldSince>>);

impl PartialEq for HeldRecord {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for HeldRecord {}
impl PartialOrd for HeldRecord {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for HeldRecord {
    fn cmp(&self, _: &Self) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}
impl std::hash::Hash for HeldRecord {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

/// The compiled definitions of the file a specification is written in. Not part
/// of the specification's identity.
#[derive(Clone, Default)]
pub struct DescriptionDefinitions(pub Arc<std::sync::OnceLock<Vec<CompositeResourceDefinition>>>);

impl DescriptionDefinitions {
    pub(in crate::kernel) fn get(&self) -> &[CompositeResourceDefinition] {
        self.0.get().map_or(&[], |definitions| definitions)
    }
}
impl PartialEq for DescriptionDefinitions {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for DescriptionDefinitions {}
impl PartialOrd for DescriptionDefinitions {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for DescriptionDefinitions {
    fn cmp(&self, _: &Self) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}
impl std::hash::Hash for DescriptionDefinitions {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}
impl std::fmt::Debug for DescriptionDefinitions {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("DescriptionDefinitions")
    }
}

/// The state a specification describes a resource in.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SpecResourceMoment {
    pub point: SpecPoint,
    /// Whether the resource owns every cell its footprint is read from.
    pub while_held: bool,
    /// The record of the state at `point`, when that is `SpecPoint::At`.
    pub held: HeldRecord,
}

impl std::fmt::Debug for HeldRecord {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("HeldRecord")
    }
}

impl Resource {
    /// This resource as a `contains` or `separate` fact in `state` names it: a
    /// named resource whose footprint is read from memory records the state it
    /// has covered the same bytes since, and any other is unchanged. A
    /// constant number of indexed lookups per operand; `definitions` is sorted
    /// by name.
    pub fn described_in(
        &self,
        definitions: &[CompositeResourceDefinition],
        state: &StateDescription,
    ) -> Self {
        match self {
            Self::Star(pair) => Self::star(
                pair.0.described_in(definitions, state),
                pair.1.described_in(definitions, state),
            ),
            Self::Composite { name, arguments } if arguments.moment().is_none() => {
                match CompositeResourceDefinition::footprint_moment(definitions, name) {
                    Some(while_held) => self.with_moment(Some(state.moment_of(self, while_held))),
                    None => self.clone(),
                }
            }
            Self::Instance(instance) if instance.arguments.moment().is_none() => {
                match CompositeResourceDefinition::footprint_moment(definitions, instance.name()) {
                    Some(while_held) => self.with_moment(Some(state.moment_of(self, while_held))),
                    None => self.clone(),
                }
            }
            _ => self.clone(),
        }
    }

    /// The state this named resource is described in.
    pub fn moment(&self) -> Option<&ResourceMoment> {
        match self {
            Self::Composite { arguments, .. } => arguments.moment(),
            Self::Instance(instance) => instance.arguments.moment(),
            _ => None,
        }
    }

    /// The descriptions a fact made in `state` may name this resource by,
    /// where its definition is not at hand. At most two.
    pub(in crate::kernel) fn descriptions_in(&self, state: &StateDescription) -> Vec<Self> {
        match self {
            Self::Composite { .. } | Self::Instance(_) if self.moment().is_none() => [true, false]
                .map(|while_held| self.with_moment(Some(state.moment_of(self, while_held))))
                .into(),
            _ => vec![self.clone()],
        }
    }

    /// Whether this description names the resource of `state`.
    pub fn names_resource_of(&self, state: &StateDescription) -> bool {
        self.moment()
            .is_some_and(|moment| state.is_described_by(&self.with_moment(None), moment))
    }

    /// This resource as a state holds it, described in none.
    pub fn undescribed(&self) -> Self {
        self.with_moment(None)
    }

    pub(in crate::kernel) fn with_moment(&self, moment: Option<ResourceMoment>) -> Self {
        match self {
            Self::Composite { name, arguments } => Self::Composite {
                name: name.clone(),
                arguments: arguments.with_moment(moment),
            },
            Self::Instance(instance) => {
                let mut described = instance.clone();
                described.arguments = instance.arguments.with_moment(moment);
                Self::Instance(described)
            }
            _ => self.clone(),
        }
    }

    /// This description, which names a resource of `state`, as a fact made in
    /// `state` states it. Replacing an argument can leave a resource described
    /// in the current memory that has been held, under its new arguments,
    /// since an earlier one. A constant number of indexed lookups per operand.
    pub(in crate::kernel) fn restated_in(&self, state: &StateDescription) -> Self {
        match self {
            Self::Star(pair) => Self::star(pair.0.restated_in(state), pair.1.restated_in(state)),
            _ => match self.moment() {
                Some(moment) if moment.while_held && moment.memory == state.current.memory => {
                    let plain = self.undescribed();
                    let moment = state.moment_of(&plain, true);
                    plain.with_moment(Some(moment))
                }
                _ => self.clone(),
            },
        }
    }

    /// The resource of `state` that this description names: a description of
    /// other bytes names none, and stays as it is.
    pub fn held_in(&self, state: &StateDescription) -> Self {
        match self {
            Self::Star(pair) => Self::star(pair.0.held_in(state), pair.1.held_in(state)),
            _ if self.names_resource_of(state) => self.with_moment(None),
            _ => self.clone(),
        }
    }
}

impl ExecutionState {
    /// This state as descriptions of resources name it.
    pub fn description(&self) -> StateDescription {
        StateDescription::reached_by(self.live_held_since().cloned(), || {
            ResourceMoment::current(self)
        })
    }

    pub fn held_record(&self) -> HeldRecord {
        HeldRecord(self.held_since.clone())
    }

    pub(super) fn live_held_since(&self) -> Option<&Arc<HeldSince>> {
        self.held_since.as_ref().filter(|record| {
            !self.has_staged_steps()
                && record.reached.1.is_some()
                && record.reached.1 == self.program_point_id()
                && record.reached.0 == intern_memory_ref(self.memory())
        })
    }

    /// This state's record, with what proof steps folded and opened since it
    /// was extended.
    fn held_since_here(&self) -> HeldSince {
        match self.live_held_since() {
            Some(record) => {
                let mut record = (**record).clone();
                let now = record.here.clone();
                record.see(self.resources(), &now, true);
                record.see_scopes(&self.population_access, &now);
                record
            }
            None => HeldSince::starting_at(self),
        }
    }

    /// Bring this state's record up to what function entry finished holding.
    /// Entry starts the record while it still builds its resources, and each
    /// rebuild names them anew: left as it is, the first step would read all
    /// of them.
    pub fn settle_held_since_at_entry(&mut self) {
        if self.live_held_since().is_some() {
            self.held_since = Some(Arc::new(self.held_since_here()));
        }
    }

    /// Take over the record of `before`, which this state is with a resource
    /// opened or folded. That writes nothing, but can leave memory in another
    /// form: a proof-only view of the state the record reached.
    pub(super) fn keep_held_since_over_rewrite(&mut self, before: &Self) {
        if self.live_held_since().is_some()
            || self.has_staged_steps()
            || self.program_point_id() != before.program_point_id()
        {
            return;
        }
        let mut record = match before.live_held_since() {
            Some(record) => (**record).clone(),
            None => HeldSince::starting_at(before),
        };
        record.reached.0 = intern_memory_ref(self.memory());
        self.held_since = Some(Arc::new(record));
    }

    /// File what opening a resource exposed. One a proof step folded or closed
    /// since the last statement and that is gone again is held at no program
    /// point, so none names it.
    pub(super) fn file_opened_extent(&mut self, key: OpenedKey, mut extent: OpenedExtent) {
        let Some(record) = self.live_held_since() else {
            return;
        };
        let earlier = record.opened.get(&key);
        let resource = extent.resource.undescribed();
        if self.resources().holding_occurrence(&resource).is_none() {
            let seen = record.seen.holding_occurrence(&resource).is_some();
            extent.named = match &resource {
                Resource::Instance(instance) => {
                    let minted = instance
                        .introduction()
                        .is_some_and(|made| made.minted_by.proof_step_callee().is_none());
                    let opened_at = extent.resource.moment().and_then(|at| at.point.id());
                    seen && record.open.get(&resource).is_none()
                        && (minted || opened_at != self.program_point_id())
                }
                _ => seen || !earlier.is_some_and(|earlier| earlier.folded_as(&extent.resource)),
            };
        }
        let filed = extent.filed_over(earlier);
        self.put_opened_extent(key, filed);
    }

    pub(super) fn put_opened_extent(&mut self, key: OpenedKey, extent: Arc<OpenedExtent>) {
        if self.live_held_since().is_some()
            && let Some(record) = &mut self.held_since
        {
            Arc::make_mut(record).opened.insert(key, extent);
        }
    }

    pub(super) fn opened_extent(&self, key: &OpenedKey) -> Option<&OpenedExtent> {
        Some(self.live_held_since()?.opened.get(key)?)
    }

    /// Extend `before`'s record to this state, one executed step later. The
    /// step writes only memory `before` holds in raw form or gives up, so a
    /// resource held through it covers what it did.
    ///
    /// A state with staged steps stands at no point yet. Its record is
    /// extended when its region completes.
    pub(in crate::kernel) fn continue_held_since(&mut self, before: &Self) {
        if self.has_staged_steps() || before.has_staged_steps() {
            return;
        }
        let mut record = before.held_since_here();
        let after = ResourceMoment::current(self);
        let same_memory = ResourceMoment::place_of(self).0 == record.reached.0;
        record.reach(self, &after);
        record.see(self.resources(), &after, same_memory);
        record.see_scopes(&self.population_access, &after);
        self.held_since = Some(Arc::new(record));
    }

    /// What opening the member `name(arguments)` of `before` exposed here. The
    /// cost is the pieces of its body.
    pub(in crate::kernel) fn body_exposed_since(
        &self,
        before: &Self,
        name: &str,
        arguments: &super::ResourceArguments,
    ) -> Option<ExposedBody> {
        if self.has_staged_steps() || before.has_staged_steps() {
            return None;
        }
        let head = Resource::Composite {
            name: name.to_owned(),
            arguments: arguments.clone(),
        };
        let stretch = before.held_since_here().stretch(&head)?.clone();
        let opened = self.held_since_here();
        let pieces = before
            .resources()
            .occurrence_changes(self.resources())
            .into_iter()
            .filter(|(_, held)| *held)
            .map(|(occurrence, _)| {
                let piece = self.resources().resource_of_occurrence(occurrence)?.clone();
                let first = opened.first_state(&piece).cloned();
                Some((occurrence, piece, first))
            })
            .collect::<Option<Arc<[_]>>>()?;
        Some(ExposedBody {
            head,
            stretch,
            pieces,
        })
    }

    /// The body `exposed` describes was closed here, by taking `returned` from
    /// what `before` holds. A piece is a memory range, which names its bytes,
    /// or a resource that owns every cell its footprint is read from and was
    /// held folded throughout. So when exactly the exposed pieces went back,
    /// the member covers what it did before the opening, whatever was written
    /// meanwhile, and its stretch goes on. A part named through a cell written
    /// there may have moved. The cost is the pieces.
    pub(in crate::kernel) fn resume_held_since(
        &mut self,
        exposed: &ExposedBody,
        before: &Self,
        returned: &[ResourceFact],
        definitions: &[CompositeResourceDefinition],
    ) {
        if self.has_staged_steps()
            || before.has_staged_steps()
            || exposed.pieces.is_empty()
            || returned.len() != exposed.pieces.len()
            || !returned.iter().all(ResourceFact::is_own)
        {
            return;
        }
        // Views the close publishes, or that leave with a piece they were
        // published from, own nothing.
        let mut changes = before.resources().occurrence_changes(self.resources());
        changes.retain(|(occurrence, held)| {
            let holder = if *held { &*self } else { before };
            holder
                .resources()
                .owned_fact_for_occurrence(*occurrence)
                .is_some()
        });
        if changes.len() != exposed.pieces.len() || changes.iter().any(|(_, held)| *held) {
            return;
        }
        // A memory range is its bytes, whichever occurrence holds it: a call
        // returns the same range as a new one.
        let mut ranges = Vec::new();
        let mut folded = std::collections::BTreeSet::new();
        for (occurrence, _) in changes {
            match before.resources().resource_of_occurrence(occurrence) {
                Some(Resource::Memory(range)) => ranges.push(range),
                Some(Resource::Composite { .. }) => {
                    folded.insert(occurrence);
                }
                _ => return,
            }
        }
        let mut exposed_ranges = Vec::new();
        let held = before.held_since_here();
        let went_back = exposed.pieces.iter().all(|(occurrence, piece, first)| {
            crate::instrumentation::record_deterministic_work(1);
            match piece {
                Resource::Memory(range) => {
                    exposed_ranges.push(range);
                    true
                }
                Resource::Composite { name, .. } => {
                    folded.contains(occurrence)
                        && match CompositeResourceDefinition::footprint_moment(definitions, name) {
                            None => true,
                            Some(owns_what_it_reads) => {
                                owns_what_it_reads
                                    && first.is_some()
                                    && held.first_state(piece) == first.as_ref()
                            }
                        }
                }
                _ => false,
            }
        });
        ranges.sort();
        exposed_ranges.sort();
        let went_back = went_back && ranges == exposed_ranges;
        if !went_back {
            return;
        }
        let mut record = self.held_since_here();
        let Some(occurrence) = record.seen.holding_occurrence(&exposed.head) else {
            return;
        };
        let mut stretch = exposed.stretch.clone();
        // An open member has no first state once its body can have been written.
        if held.first_state(&exposed.head).is_none() {
            stretch.unwritten = record.here.clone();
        }
        record.produced.insert(occurrence, stretch);
        self.held_since = Some(Arc::new(record));
    }

    /// A proof-only view of this state's memory is about to replace it. What
    /// was described before the view was made is described as it was.
    pub(super) fn keep_held_since_over(&mut self, source: &SharedMemory, view: &SharedMemory) {
        if source == view {
            return;
        }
        if self.live_held_since().is_none() {
            self.held_since = self.held_since_or_started();
        }
        if let Some(record) = &mut self.held_since
            && record.reached.0 == *source
        {
            Arc::make_mut(record).reached.0 = view.clone();
        }
    }

    /// This state's record, or one that starts here where there is none. What
    /// it says is of the resources this state holds, so it is started before
    /// a view of the state without them is made.
    pub(super) fn held_since_or_started(&self) -> Option<Arc<HeldSince>> {
        if self.live_held_since().is_some()
            || self.has_staged_steps()
            || self.program_point_id().is_none()
        {
            return self.held_since.clone();
        }
        Some(Arc::new(HeldSince::starting_at(self)))
    }

    /// Take the record of `other`, which holds the same resources in the same
    /// memory.
    pub(in crate::kernel) fn share_held_since_of(&mut self, other: &Self) {
        self.held_since = other.held_since.clone();
    }

    pub(in crate::kernel) fn forget_held_since(&mut self) {
        self.held_since = None;
    }

    /// Leave a loop's body for the enclosing frame, which holds again what
    /// the loop withheld from the body.
    pub(in crate::kernel) fn leave_loop_held_since(&mut self) {
        self.held_since = self
            .live_held_since()
            .and_then(|record| record.withheld.as_deref())
            .map(|frame| {
                let mut frame = frame.clone();
                frame.reach(self, &ResourceMoment::current(self));
                Arc::new(frame)
            });
    }

    /// Continue the records of `arms` at this state, where they join. A
    /// resource every arm has held since one state keeps it, and any other
    /// starts here. The cost is what the arms changed.
    pub(super) fn join_held_since(&mut self, arms: &[&Self]) {
        self.held_since = None;
        if self.has_staged_steps() || arms.iter().any(|arm| arm.has_staged_steps()) {
            return;
        }
        let now = ResourceMoment::current(self);
        let mut arms = arms.iter().map(|arm| arm.held_since_here());
        let Some(first) = arms.next() else {
            return;
        };
        let mut joined = first.clone();
        for arm in arms {
            if !first.shares_frame_with(&arm) || first.scopes != arm.scopes {
                return;
            }
            // What an opening exposed was read under its own path's facts.
            if !joined.opened.shares_root_with(&arm.opened) {
                joined.opened = PersistentMap::default();
            }
            for occurrence in first.differences_from(&arm) {
                let Some(resource) = first.seen.resource_of_occurrence(occurrence) else {
                    continue;
                };
                let held = joined.stretch(resource);
                let arm = arm.stretch(resource);
                if held == arm {
                    continue;
                }
                let mut stretch = Stretch::starting_at(&now);
                if let (Some(held), Some(arm)) = (held, arm)
                    && held.first == arm.first
                {
                    stretch.first = held.first.clone();
                }
                joined.produced.insert(occurrence, stretch);
            }
        }
        // An interface join installs what this state holds later, so the next
        // use of the record takes the changes from the arms, not this.
        joined.reach(self, &now);
        self.held_since = Some(Arc::new(joined));
    }

    /// Give a loop's head `top`, and the state `body` its body starts in, the
    /// records an arbitrary visit has. A loop that may write memory changes
    /// only what it declares: `withheld` is the rest of what `entry` holds,
    /// and `None` when the body holds everything. The cost is the resources
    /// the loop declares.
    pub(in crate::kernel) fn enter_loop_held_since(
        entry: &Self,
        top: &mut Self,
        body: &mut Self,
        withheld: Option<&ResourceContext>,
        may_write: bool,
    ) {
        if [entry, top, body]
            .iter()
            .any(|state| state.has_staged_steps())
        {
            top.forget_held_since();
            body.forget_held_since();
            return;
        }
        let head = ResourceMoment::current(top);
        let outer = entry.held_since_here();
        let mut record = outer.clone();
        record.reach(top, &head);
        if may_write {
            match withheld {
                Some(withheld) => {
                    // What the loop declared starts again at the head.
                    record.see(withheld, &head, true);
                    record.see(top.resources(), &head, false);
                }
                None => {
                    record = HeldSince {
                        withheld: record.withheld.clone(),
                        ..HeldSince::starting_at(top)
                    };
                }
            }
        }
        let mut inside = HeldSince::starting_at(body);
        if let Some(withheld) = withheld {
            if !may_write {
                inside.produced = declared_first_states(body, &record);
            }
            let mut frame = outer;
            frame.see(withheld, &head, true);
            inside.withheld = Some(Arc::new(frame));
        } else {
            inside = record.clone();
            inside.see(body.resources(), &head, true);
        }
        inside.reach(body, &ResourceMoment::current(body));
        top.held_since = Some(Arc::new(record));
        body.held_since = Some(Arc::new(inside));
    }
}

/// The first states `record` has for the resources `body` owns.
fn declared_first_states(
    body: &ExecutionState,
    record: &HeldSince,
) -> PersistentMap<ResourceOccurrenceId, Stretch> {
    let mut first = PersistentMap::default();
    for fact in body.resources().facts() {
        crate::instrumentation::record_deterministic_work(1);
        if let ResourceFact::Own(resource @ (Resource::Composite { .. } | Resource::Instance(_)), _) =
            fact
            && let Some((occurrence, _)) = body.resources().unique_owned_occurrence_for_fact(fact)
            && let Some(stretch) = record.stretch(resource)
        {
            first.insert(occurrence, stretch.clone());
        }
    }
    first
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/primitives/held_since.rs");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Variable;
    use crate::kernel::primitives::{Address, SymbolicMemory};

    #[test]
    fn a_view_of_a_state_without_a_record_is_described_as_the_state() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().with_memory(SymbolicMemory::new());
        assert!(state.live_held_since().is_none());
        let named = state.memory().clone().store(
            Address::symbolic(Variable(910_000)),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let view = state
            .clone()
            .with_materialized_memory_at_current_point(named);
        assert_ne!(
            intern_memory_ref(view.memory()),
            intern_memory_ref(state.memory())
        );
        assert_eq!(view.description().current, state.description().current);
    }

    #[test]
    fn a_view_named_by_its_point_alone_is_described_as_the_state() {
        // A predicate's argument carries a point and no record.
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().with_memory(SymbolicMemory::new());
        let slot = Address::symbolic(Variable(910_002));
        let view = state
            .clone()
            .with_initialization_view([], [(slot.clone(), 4)]);
        let point = view.program_point();
        assert_ne!(point.seen_memory(), intern_memory_ref(state.memory()));
        assert_eq!(
            StateDescription::at_point(&point).current,
            state.description().current
        );
        assert_eq!(
            ExecutionState::at_point(&point).description().current,
            state.description().current
        );
        // Memory that is not known to be a view of the point's state is not
        // taken for that state.
        let other = state
            .memory()
            .clone()
            .store(slot, crate::kernel::test_terms::int32_literal_value(1));
        let other = state
            .clone()
            .with_materialized_memory_at_current_point(other);
        assert_ne!(
            StateDescription::at_point(&other.program_point()).current,
            state.description().current
        );
    }

    #[test]
    fn a_view_made_without_the_resources_of_a_state_records_what_it_holds() {
        let _session = crate::kernel::VerificationSession::enter();
        let resource = Resource::Composite {
            name: "held".into(),
            arguments: Vec::<crate::kernel::AlgebraicValue>::new().into(),
        };
        let mut state = ExecutionState::new().with_memory(SymbolicMemory::new());
        state.resources =
            ResourceContext::new().unchecked_with_fact(ResourceFact::own(resource.clone()));
        let named = state.memory().clone().store(
            Address::symbolic(Variable(910_001)),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let bare =
            ExecutionState::at_state(&state).with_materialized_memory_at_current_point(named);
        state.keep_memory_of(&bare);
        let record = state.live_held_since().expect("the view has a record");
        assert!(record.seen.holding_occurrence(&resource).is_some());
    }
}
