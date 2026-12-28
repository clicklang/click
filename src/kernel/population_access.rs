//! Exclusive sequential population openings. Membership remains in the
//! resource context, but cannot independently reopen a suspended body.
use super::{
    ExecutionState, PureFactContext, Resource, ResourceArguments, ResourceContext, ResourceFact,
    ResourceMoment, SharedMemory, program_point::ProgramPointId,
};
use crate::persistent::PersistentSet;
use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum Key {
    Family(String, ResourceArguments),
    Instance(Arc<super::ResourceInstance>),
}
impl Key {
    /// The member this opening leaves listed beside its exposed body. An open
    /// instance is not listed: opening it consumed it.
    fn member(&self) -> Option<Resource> {
        match self {
            Self::Family(name, arguments) => Some(Resource::Composite {
                name: name.clone(),
                arguments: arguments.clone(),
            }),
            Self::Instance(_) => None,
        }
    }
}
/// Why a transition that would take an open member is refused.
pub(in crate::kernel) const OPEN_MEMBER_REFUSAL: &str =
    "population body is open; pass explicit body pieces instead of population membership";

#[derive(Clone, Default)]
pub(super) struct PopulationAccess(Option<Arc<Frame>>);
type Place = (SharedMemory, Option<ProgramPointId>);
struct Frame {
    id: u64,
    key: Key,
    active: PersistentSet<Key>,
    parent: PopulationAccess,
    /// The partition the member stood in when its body was opened, without
    /// the heads already open then, and the place it was opened at. The
    /// member's own body is no part of it. A step in the body can change what
    /// the member covers, so it says nothing at any other place.
    beside: Option<(ResourceContext, Place)>,
    /// What opening the body exposed, to tell at the close whether the member
    /// covers what it did before.
    exposed: Option<super::primitives::held_since::ExposedBody>,
}
impl PopulationAccess {
    fn id(&self) -> u64 {
        self.0.as_ref().map_or(0, |frame| frame.id)
    }
    fn contains(&self, key: &Key) -> bool {
        self.0
            .as_ref()
            .is_some_and(|frame| frame.active.contains(key))
    }
    fn open(
        &self,
        key: Key,
        beside: Option<(ResourceContext, Place)>,
        exposed: Option<super::primitives::held_since::ExposedBody>,
    ) -> Result<Self, &'static str> {
        if self.contains(&key) {
            return Err("population body is already open");
        }
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        assert_ne!(id, 0, "population access identity exhausted");
        let active = self
            .0
            .as_ref()
            .map_or_else(PersistentSet::default, |frame| frame.active.clone())
            .with_value(key.clone());
        Ok(Self(Some(Arc::new(Frame {
            id,
            key,
            active,
            parent: self.clone(),
            beside,
            exposed,
        }))))
    }
    fn close(&self, key: &Key) -> Result<Self, &'static str> {
        let frame = self.0.as_ref().ok_or(
            "population has no open restoration scope; use `create(...)` for a new member",
        )?;
        if &frame.key != key {
            return Err("population restoration scopes must close in order");
        }
        Ok(frame.parent.clone())
    }
}
impl PartialEq for PopulationAccess {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}
impl Eq for PopulationAccess {}
impl PartialOrd for PopulationAccess {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PopulationAccess {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}
impl std::hash::Hash for PopulationAccess {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id().hash(state);
    }
}
impl std::fmt::Debug for PopulationAccess {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("PopulationAccess").field(&self.id()).finish()
    }
}
impl PopulationAccess {
    /// The heads of the members whose scopes closed and opened between this
    /// state and `after`. Scopes nest and their identities rise, so only the
    /// scopes the two do not share are visited.
    pub(super) fn member_changes(&self, after: &Self) -> (Vec<Resource>, Vec<Resource>) {
        let (mut old, mut new) = (self, after);
        let (mut closed, mut opened) = (Vec::new(), Vec::new());
        while old.id() != new.id() {
            crate::instrumentation::record_deterministic_work(1);
            let (from, into) = if old.id() > new.id() {
                (&mut old, &mut closed)
            } else {
                (&mut new, &mut opened)
            };
            let Some(frame) = from.0.as_deref() else {
                break;
            };
            into.extend(frame.key.member());
            *from = &frame.parent;
        }
        (closed, opened)
    }

    pub(super) fn checks_rewrite(&self, after: &Self, key: &(String, ResourceArguments)) -> bool {
        self.checks_key(after, &Key::Family(key.0.clone(), key.1.clone()))
    }
    pub(super) fn checks_instance_open(
        &self,
        after: &Self,
        instance: &super::ResourceInstance,
    ) -> bool {
        after.0.as_ref().is_some_and(|frame| {
            frame.parent == *self
                && matches!(&frame.key, Key::Instance(held) if held.as_ref() == instance)
                && !self.contains(&frame.key)
        })
    }
    fn checks_key(&self, after: &Self, key: &Key) -> bool {
        self == after
            || after.0.as_ref().is_some_and(|frame| {
                frame.parent == *self && &frame.key == key && !self.contains(key)
            })
            || self
                .0
                .as_ref()
                .is_some_and(|frame| frame.parent == *after && &frame.key == key)
    }
}
impl ExecutionState {
    /// The population whose function-entry count is `variable`, if any.
    pub fn population_with_entry_count(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<crate::kernel::ResourceDescription> {
        self.population_effects
            .creation
            .as_ref()?
            .entry_count_population(variable)
            .cloned()
    }
    /// What `variable` is the function-entry count of in this state, for
    /// spelling a fact about it `old(count(...))`.
    pub fn population_entry_count(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<crate::kernel::model_fields::PopulationEntryCount> {
        self.population_effects
            .creation
            .as_ref()?
            .entry_count_of(variable)
    }
    /// Whether this state still counts exactly the imported population
    /// total `variable`.
    pub fn population_total_unchanged(&self, variable: crate::kernel::Variable) -> bool {
        self.population_effects
            .creation
            .as_ref()
            .is_some_and(|creation| creation.imported_total_unchanged(variable))
    }
    /// For a population total a lock acquired, the program point the lock
    /// started from; `None` for a total that entered with the function.
    pub fn population_count_acquired_point(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<crate::kernel::program_point::ProgramPointId> {
        self.population_effects
            .creation
            .as_ref()?
            .entry_count_acquired_point(variable)
    }
    /// The heads of this state's open members, innermost scope first. An
    /// open instance is not among them: opening it consumed it.
    pub(super) fn open_population_members(&self) -> impl Iterator<Item = ResourceFact> + '_ {
        std::iter::successors(self.population_access.0.as_deref(), |frame| {
            frame.parent.0.as_deref()
        })
        .filter_map(|frame| frame.key.member().map(ResourceFact::own))
    }

    /// The owners in `resources` that may keep a cell across another
    /// party's write.
    ///
    /// An open member's head stays listed beside its exposed body, and the
    /// body may be what the other party was given. So the head keeps
    /// nothing; what is still held of the body keeps its own cells. Each open
    /// scope costs one indexed removal, which finds an equal spelling too. A
    /// member that is neither owned nor viewed here was moved away while
    /// open, and then nothing is kept.
    pub(in crate::kernel) fn owners_kept_outside_open_members(
        &self,
        resources: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> ResourceContext {
        let mut kept = resources.clone();
        for member in self.open_population_members() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(rest) = kept
                .clone()
                .without_fact_incrementally(&member, assumptions)
            {
                kept = rest;
            } else if !kept
                .satisfies_fact(&ResourceFact::View(member.resource().clone()), assumptions)
            {
                return ResourceContext::default();
            }
        }
        kept
    }

    /// The held resources that are members of one partition: what is held,
    /// without the open heads, whose bytes their exposed bodies account for.
    pub(in crate::kernel) fn held_partition(
        &self,
        assumptions: &PureFactContext,
    ) -> ResourceContext {
        if self.population_access.0.is_none() {
            return self.resources.clone();
        }
        self.owners_kept_outside_open_members(&self.resources, assumptions)
    }

    /// The facts that holding this state's partition supports.
    pub fn observable_facts_assuming_valid(
        &self,
        assumptions: &PureFactContext,
    ) -> Vec<super::Proposition> {
        self.held_partition(assumptions)
            .observable_facts_assuming_valid(assumptions)
    }

    /// Whether two held resources are separate members, by `separates` asked
    /// of a partition.
    ///
    /// An open member's head stays listed beside its exposed body, so the
    /// held resources are a partition only without the open heads. Until the
    /// next step, a head is also separate from what stood beside it when its
    /// body was opened, which holds nothing that came out of that body.
    pub(in crate::kernel) fn separates_held_members(
        &self,
        assumptions: &PureFactContext,
        separates: impl Fn(&ResourceContext) -> bool,
    ) -> bool {
        separates(&self.resources)
            && (self.population_access.0.is_none()
                || separates(&self.held_partition(assumptions))
                || std::iter::successors(self.population_access.0.as_deref(), |frame| {
                    frame.parent.0.as_deref()
                })
                .filter_map(|frame| frame.beside.as_ref())
                .any(|(beside, opened)| {
                    *opened == ResourceMoment::current(self).place() && separates(beside)
                }))
    }

    pub fn has_open_resource_bodies(&self) -> bool {
        self.population_access.0.is_some()
    }

    /// The members with open bodies that `resources` owns, and what it holds
    /// without them. Each open body takes its own member, so two bodies opened
    /// under equal names are not both served by one. A body opened from a view
    /// leaves no owned member behind: nothing can write it, and there is
    /// nothing to give away.
    fn split_owned_open_members(
        &self,
        resources: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> (Vec<ResourceFact>, ResourceContext) {
        let mut owned = Vec::new();
        let mut rest = resources.clone();
        for member in self.open_population_members() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(next) = rest
                .clone()
                .without_fact_incrementally(&member, assumptions)
            {
                rest = next;
                owned.push(member);
            }
        }
        (owned, rest)
    }

    /// Whether this state and `other` own the same open members, and `same`
    /// holds of what each has beside them.
    ///
    /// An open member stays listed beside its exposed body. It answers only
    /// for itself: compared with the rest by its definition, it would supply a
    /// cell of its body that is gone. Each open scope costs one indexed
    /// removal on either side.
    pub(in crate::kernel) fn resources_match_beside_open_members(
        &self,
        other: &Self,
        assumptions: &PureFactContext,
        same: impl FnOnce(&ResourceContext, &ResourceContext) -> bool,
    ) -> bool {
        let (open, rest) = self.split_owned_open_members(&self.resources, assumptions);
        let (other_open, other_rest) =
            other.split_owned_open_members(&other.resources, assumptions);
        open == other_open && same(&rest, &other_rest)
    }

    /// Whether `remaining`, what a transition leaves of `before`, still holds
    /// every open member `before` owned. A transition that took one would hand
    /// out the body a second time. Asking what is left, not how the taken
    /// resource was spelled, covers equal arguments and members taken inside
    /// another resource. A transition that takes no composite is settled
    /// without visiting the open bodies.
    pub(in crate::kernel) fn keeps_open_members(
        &self,
        before: &ResourceContext,
        remaining: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> bool {
        self.population_access.0.is_none()
            || before
                .owned_composite_facts()
                .ptr_eq(remaining.owned_composite_facts())
            || self
                .split_owned_open_members(before, assumptions)
                .0
                .iter()
                .try_fold(remaining.clone(), |remaining, member| {
                    remaining.without_fact_incrementally(member, assumptions)
                })
                .is_some()
    }

    /// `resources` without the owned members whose bodies are open. Such a
    /// member stays listed beside its exposed body, which alone says what is
    /// still held of it. One indexed removal per open body.
    pub(in crate::kernel) fn without_open_members(
        &self,
        resources: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> ResourceContext {
        self.split_owned_open_members(resources, assumptions).1
    }

    /// Whether `view` can only be served by an owned member whose body is
    /// open. The member's facts may not hold until its body is restored.
    pub(in crate::kernel) fn views_open_member(
        &self,
        view: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> bool {
        self.population_access.0.is_some()
            && !self
                .without_open_members(&self.resources, assumptions)
                .satisfies_fact(view, assumptions)
    }

    /// The restoration right belongs to this exact immutable member. Merely
    /// supplying the same field values cannot create a new member.
    pub(super) fn access_member_instance(
        &mut self,
        instance: &super::ResourceInstance,
        opening: bool,
    ) -> Result<(), &'static str> {
        let key = Key::Instance(Arc::new(instance.clone()));
        self.population_access = if opening {
            // Opening an instance consumed its head: nothing is asked beside it.
            self.population_access.open(key, None, None)?
        } else {
            self.population_access.close(&key)?
        };
        Ok(())
    }
    pub fn population_body_is_open(&self, name: &str, arguments: &ResourceArguments) -> bool {
        if self.population_access.0.is_none() {
            return false;
        }
        let key = Key::Family(name.to_owned(), arguments.clone());
        self.population_access.contains(&key)
    }
    /// Opens the body of a member that `before` holds folded.
    pub fn open_population_body(
        mut self,
        name: String,
        arguments: ResourceArguments,
        before: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> Result<Self, &'static str> {
        let beside = before.owners_kept_outside_open_members(&before.resources, assumptions);
        let opened = ResourceMoment::current(&self).place();
        let exposed = self.body_exposed_since(before, &name, &arguments);
        self.population_access = self.population_access.open(
            Key::Family(name, arguments),
            Some((beside, opened)),
            exposed,
        )?;
        Ok(self)
    }
    /// `written` as the innermost open scope names it, when the two are known
    /// equal. A scope is opened under the held member's name, and its close
    /// restores that member whatever equal name the proof wrote. Only the
    /// innermost scope can close, so this is one comparison.
    pub fn innermost_open_member(
        &self,
        written: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> Option<ResourceFact> {
        let member = self.open_population_members().next()?;
        crate::instrumentation::record_deterministic_work(1);
        super::primitives::exact_resources_proven_equal(
            member.resource(),
            written.resource(),
            assumptions,
        )
        .then(|| match written {
            ResourceFact::View(_) => ResourceFact::View(member.resource().clone()),
            _ => member,
        })
    }
    /// Closes the innermost open body, which gave `returned` of what `before`
    /// holds back to its member.
    pub fn close_population_body(
        mut self,
        name: String,
        arguments: ResourceArguments,
        before: &ExecutionState,
        returned: &[ResourceFact],
        definitions: &[super::CompositeResourceDefinition],
    ) -> Result<Self, &'static str> {
        let exposed = self
            .population_access
            .0
            .as_ref()
            .and_then(|frame| frame.exposed.clone());
        self.population_access = self
            .population_access
            .close(&Key::Family(name, arguments))?;
        if let Some(exposed) = exposed {
            self.resume_held_since(&exposed, before, returned, definitions);
        }
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn key(index: usize) -> Key {
        Key::Family(
            format!("population-{index:08}"),
            ResourceArguments::default(),
        )
    }
    #[test]
    fn scopes_are_exclusive_ordered_and_cannot_reuse_an_old_epoch() {
        let closed = PopulationAccess::default();
        let outer = closed.open(key(1), None, None).unwrap();
        assert!(outer.open(key(1), None, None).is_err());
        let inner = outer.open(key(2), None, None).unwrap();
        assert!(inner.close(&key(1)).is_err());
        assert_eq!(inner.close(&key(2)).unwrap(), outer);
        assert_eq!(outer.close(&key(1)).unwrap(), closed);
        let reopened = closed.open(key(1), None, None).unwrap();
        assert_ne!(outer, reopened);
        assert!(!outer.checks_key(&reopened, &key(1)));
        assert!(!closed.checks_key(&inner, &key(2)));
        assert!(!outer.checks_key(&closed, &key(2)));
        assert!(closed.checks_key(&outer, &key(1)));
        assert!(outer.checks_key(&closed, &key(1)));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/population_access/tests.rs");
    }
}
