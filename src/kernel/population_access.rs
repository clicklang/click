//! Exclusive sequential population openings. Membership remains in the
//! resource context, but cannot independently reopen a suspended body.
use super::{
    ExecutionState, PureFactContext, Resource, ResourceArguments, ResourceContext, ResourceFact,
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
/// The members of an ownership partition whose bodies are open. Each is listed
/// beside its own exposed body, so it is not another owner of what the body
/// owns.
#[derive(Clone, Default, Eq, PartialEq)]
pub(super) struct OpenMembers(PersistentSet<Key>);
impl OpenMembers {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub(super) fn contains(&self, resource: &Resource) -> bool {
        if self.0.is_empty() {
            return false;
        }
        crate::instrumentation::record_deterministic_work(1);
        matches!(resource, Resource::Composite { name, arguments }
            if self.0.contains(&Key::Family(name.clone(), arguments.clone())))
    }
    pub(super) fn renamed(&self, rename: impl Fn(&Resource) -> Resource) -> Self {
        Self(
            self.members()
                .filter_map(|member| match rename(&member) {
                    Resource::Composite { name, arguments } => Some(Key::Family(name, arguments)),
                    _ => None,
                })
                .fold(PersistentSet::default(), |set, key| set.with_value(key)),
        )
    }
    pub(super) fn members(&self) -> impl Iterator<Item = Resource> + '_ {
        self.0.iter().filter_map(Key::member)
    }
}
impl PartialOrd for OpenMembers {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for OpenMembers {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.0.shares_root_with(&other.0) {
            return std::cmp::Ordering::Equal;
        }
        self.0.iter().cmp(other.0.iter())
    }
}
/// Why a transition that would take an open member is refused.
pub(in crate::kernel) const OPEN_MEMBER_REFUSAL: &str =
    "population body is open; pass explicit body pieces instead of population membership";

#[derive(Clone, Default)]
pub(super) struct PopulationAccess(Option<Arc<Frame>>);
struct Frame {
    id: u64,
    key: Key,
    active: PersistentSet<Key>,
    parent: PopulationAccess,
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
    fn open(&self, key: Key) -> Result<Self, &'static str> {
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
    /// What this state owns as a partition: its resources, with the members
    /// `with` scopes hold open marked, since each is listed beside the body it
    /// covers. Separation of two owners is read from this, not from the bare
    /// resources. Shares both roots.
    pub fn owner_partition(&self) -> ResourceContext {
        let mut partition = self.resources.clone();
        if let Some(frame) = &self.population_access.0 {
            partition.mark_open_members(OpenMembers(frame.active.clone()));
        }
        partition
    }

    /// The heads of this state's open members, innermost scope first.
    fn open_population_members(&self) -> impl Iterator<Item = ResourceFact> + '_ {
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

    /// Whether `view` can only be served by an owned member whose body is
    /// open. The member's facts may not hold until its body is restored.
    pub(in crate::kernel) fn views_open_member(
        &self,
        view: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> bool {
        self.population_access.0.is_some()
            && !self
                .split_owned_open_members(&self.resources, assumptions)
                .1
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
            self.population_access.open(key)?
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
    pub fn open_population_body(
        mut self,
        name: String,
        arguments: ResourceArguments,
    ) -> Result<Self, &'static str> {
        self.population_access = self.population_access.open(Key::Family(name, arguments))?;
        Ok(self)
    }
    pub fn close_population_body(
        mut self,
        name: String,
        arguments: ResourceArguments,
    ) -> Result<Self, &'static str> {
        self.population_access = self
            .population_access
            .close(&Key::Family(name, arguments))?;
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
        let outer = closed.open(key(1)).unwrap();
        assert!(outer.open(key(1)).is_err());
        let inner = outer.open(key(2)).unwrap();
        assert!(inner.close(&key(1)).is_err());
        assert_eq!(inner.close(&key(2)).unwrap(), outer);
        assert_eq!(outer.close(&key(1)).unwrap(), closed);
        let reopened = closed.open(key(1)).unwrap();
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
