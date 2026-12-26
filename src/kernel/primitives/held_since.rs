//! Since when the resources a state holds have covered what they cover now.
//!
//! A `separate` or `contains` fact about a resource whose footprint is read
//! from memory names a memory state ([`ResourceMoment`]). While such a
//! resource stays folded and held, owned or viewed, and owns every cell its
//! footprint is read from, no write can reach those cells, so it covers the same bytes in every
//! state of that stretch. All of them are described at its first state, and a
//! fact survives a write to anything else.
//!
//! The record is extended one step at a time, only by the steps that call
//! [`ExecutionState::continue_held_since`], enter or leave a loop, or join.
//! It names the memory and program point it was last extended to, so a state
//! reached in any other way has no record and describes everything in its
//! current memory: a missing extension loses facts and never keeps a false
//! one.
use super::program_point::ProgramPointId;
use super::{
    CompositeResourceDefinition, ExecutionState, MemoryDerivation, ProgramPoint, Resource,
    ResourceContext, ResourceFact, ResourceMoment, ResourceOccurrenceId, SharedMemory, SpecPoint,
    block_is_never_address_taken_local, intern_memory_ref,
};
use crate::persistent::PersistentMap;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub(in crate::kernel) struct HeldSince {
    /// The first state of every occurrence in `seen` that `produced` does not
    /// list.
    base: ResourceMoment,
    /// The first states of the occurrences folded or produced since.
    produced: PersistentMap<ResourceOccurrenceId, ResourceMoment>,
    /// What the state held when the record was last extended.
    seen: ResourceContext,
    /// The memory and point the record was last extended to.
    reached: (SharedMemory, Option<ProgramPointId>),
    /// In a loop body, the record of what the loop leaves with the enclosing
    /// frame, which the body cannot open or write.
    withheld: Option<Arc<HeldSince>>,
}

impl HeldSince {
    fn starting_at(state: &ExecutionState) -> Self {
        let base = ResourceMoment::current(state);
        Self {
            reached: base.place(),
            base,
            produced: PersistentMap::default(),
            seen: state.resources().clone(),
            withheld: None,
        }
    }

    /// The first state of the stretch `resource` has been held for. A
    /// constant number of indexed lookups per enclosing loop.
    fn first_state(&self, resource: &Resource) -> Option<&ResourceMoment> {
        crate::instrumentation::record_deterministic_work(1);
        match self.seen.holding_occurrence(resource) {
            Some(occurrence) => Some(self.produced.get(&occurrence).unwrap_or(&self.base)),
            None => self.withheld.as_ref()?.first_state(resource),
        }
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
            let Some(resource @ Resource::Composite { .. }) =
                resources.resource_of_occurrence(occurrence)
            else {
                continue;
            };
            let first = same_memory
                .then(|| self.first_state(resource).cloned())
                .flatten();
            started.push((occurrence, first.unwrap_or_else(|| now.clone())));
        }
        for occurrence in ended {
            self.produced.remove(&occurrence);
        }
        for (occurrence, first) in started {
            self.produced.insert(occurrence, first);
        }
        self.seen = resources.clone();
    }
}

/// What opening a member's body exposed, and since when the member covered it.
#[derive(Clone)]
pub(in crate::kernel) struct ExposedBody {
    head: Resource,
    /// The first state of the stretch the member was held folded for.
    first: ResourceMoment,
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
    pub(in crate::kernel) fn place(&self) -> (SharedMemory, Option<ProgramPointId>) {
        (self.memory.clone(), self.point.id())
    }

    pub(in crate::kernel) fn current(state: &ExecutionState) -> Self {
        Self {
            memory: intern_memory_ref(state.memory()),
            point: state.memory_point(),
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
    /// The state at `point`, with no record of what is held there.
    pub(in crate::kernel) fn at_point(point: &ProgramPoint) -> Self {
        Self::with_record(point, None)
    }

    pub(in crate::kernel) fn with_record(point: &ProgramPoint, held: Option<&HeldRecord>) -> Self {
        let memory = point.seen_memory();
        Self {
            held: held.and_then(|held| held.0.clone()).filter(|record| {
                point.id().is_some() && record.reached == (memory.clone(), point.id())
            }),
            current: ResourceMoment {
                memory,
                point: point.path_link().clone(),
                while_held: false,
            },
        }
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
            _ => self.clone(),
        }
    }

    /// The descriptions a fact made in `state` may name this resource by,
    /// where its definition is not at hand. At most two.
    pub(in crate::kernel) fn descriptions_in(&self, state: &StateDescription) -> Vec<Self> {
        match self {
            Self::Composite { arguments, .. } if arguments.moment().is_none() => [true, false]
                .map(|while_held| self.with_moment(Some(state.moment_of(self, while_held))))
                .into(),
            _ => vec![self.clone()],
        }
    }

    /// Whether this description names the resource of `state`.
    pub fn names_resource_of(&self, state: &StateDescription) -> bool {
        matches!(self, Self::Composite { arguments, .. }
            if arguments
                .moment()
                .is_some_and(|moment| state.is_described_by(&self.with_moment(None), moment)))
    }

    pub(in crate::kernel) fn with_moment(&self, moment: Option<ResourceMoment>) -> Self {
        match self {
            Self::Composite { name, arguments } => Self::Composite {
                name: name.clone(),
                arguments: arguments.with_moment(moment),
            },
            _ => self.clone(),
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
        StateDescription {
            current: ResourceMoment::current(self),
            held: self.live_held_since().cloned(),
        }
    }

    pub fn held_record(&self) -> HeldRecord {
        HeldRecord(self.held_since.clone())
    }

    fn live_held_since(&self) -> Option<&Arc<HeldSince>> {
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
                record.see(self.resources(), &ResourceMoment::current(self), true);
                record
            }
            None => HeldSince::starting_at(self),
        }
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
        let same_memory = after.memory == record.reached.0;
        record.see(self.resources(), &after, same_memory);
        if self.has_open_resource_bodies()
            && !same_memory
            && !writes_only_private_locals(&record.reached.0, &after.memory)
        {
            // The step may have written an open member's exposed body, and so
            // changed what its head covers. The cost is the open scopes.
            for head in self.open_population_members() {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(occurrence) = record.seen.holding_occurrence(head.resource()) {
                    record.produced.insert(occurrence, after.clone());
                }
            }
        }
        record.reached = after.place();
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
        let first = before.held_since_here().first_state(&head)?.clone();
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
            first,
            pieces,
        })
    }

    /// The body `exposed` describes was closed here, by taking `returned` from
    /// what `before` holds. A piece is a memory range, which names its bytes,
    /// or a resource that owns every cell its footprint is read from and was
    /// held folded throughout. So when exactly the exposed pieces went back,
    /// the member covers what it did before the opening, whatever was written
    /// meanwhile, and its stretch goes on. The cost is the pieces.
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
        let changes = before.resources().occurrence_changes(self.resources());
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
        record.produced.insert(occurrence, exposed.first.clone());
        self.held_since = Some(Arc::new(record));
    }

    /// The memory was replaced by a proof-only view of the same state.
    pub(super) fn keep_held_since_over(&mut self, source: &SharedMemory, view: &SharedMemory) {
        if let Some(record) = &mut self.held_since
            && record.reached.0 == *source
        {
            Arc::make_mut(record).reached.0 = view.clone();
        }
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
                Arc::new(HeldSince {
                    reached: ResourceMoment::current(self).place(),
                    ..frame.clone()
                })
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
            if !first.shares_frame_with(&arm) {
                return;
            }
            for occurrence in first.differences_from(&arm) {
                let Some(resource) = first.seen.resource_of_occurrence(occurrence) else {
                    continue;
                };
                if first.first_state(resource) != arm.first_state(resource) {
                    joined.produced.insert(occurrence, now.clone());
                }
            }
        }
        // An interface join installs what this state holds later, so the next
        // use of the record takes the changes from the arms, not this.
        joined.reached = now.place();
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
        record.reached = head.place();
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
        inside.reached = ResourceMoment::current(body).place();
        top.held_since = Some(Arc::new(record));
        body.held_since = Some(Arc::new(inside));
    }
}

/// The first states `record` has for the resources `body` owns.
fn declared_first_states(
    body: &ExecutionState,
    record: &HeldSince,
) -> PersistentMap<ResourceOccurrenceId, ResourceMoment> {
    let mut first = PersistentMap::default();
    for fact in body.resources().facts() {
        crate::instrumentation::record_deterministic_work(1);
        if let ResourceFact::Own(resource @ Resource::Composite { .. }, _) = fact
            && let Some((occurrence, _)) = body.resources().unique_owned_occurrence_for_fact(fact)
            && let Some(moment) = record.first_state(resource)
        {
            first.insert(occurrence, moment.clone());
        }
    }
    first
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/primitives/held_since.rs");
}
