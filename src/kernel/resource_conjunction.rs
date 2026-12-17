//! Session-interned conjunction nodes. Index keys contain only the two direct
//! operands; an operand conjunction is compared and hashed by its node id.
//!
//! Comparing or hashing a node reads one id and charges nothing: a hash
//! table's growth and probing follow its random seed, so a charge there
//! would make the work a lookup charges depend on that seed. Interning a
//! node charges its construction.
use super::Resource;
use std::{
    cell::RefCell,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

#[derive(Debug)]
pub struct ResourceConjunction {
    id: u64,
    children: (Resource, Resource),
}
impl std::ops::Deref for ResourceConjunction {
    type Target = (Resource, Resource);
    fn deref(&self) -> &Self::Target {
        &self.children
    }
}
impl PartialEq for ResourceConjunction {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for ResourceConjunction {}
impl PartialOrd for ResourceConjunction {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ResourceConjunction {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id.cmp(&other.id)
    }
}
impl std::hash::Hash for ResourceConjunction {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

pub(super) type Registry =
    crate::persistent::PersistentMap<(Resource, Resource), Arc<ResourceConjunction>>;
thread_local! { static NODES: RefCell<Registry> = RefCell::new(Registry::default()); }
static NEXT: AtomicU64 = AtomicU64::new(1);
pub(super) fn intern(left: Resource, right: Resource) -> Arc<ResourceConjunction> {
    crate::instrumentation::record_deterministic_work(1);
    NODES.with(|nodes| {
        let mut nodes = nodes.borrow_mut();
        let key = (left, right);
        if let Some(node) = nodes.get(&key) {
            return node.clone();
        }
        let node = Arc::new(ResourceConjunction {
            id: NEXT.fetch_add(1, Ordering::Relaxed),
            children: key.clone(),
        });
        nodes.insert(key, node.clone());
        node
    })
}
pub(super) fn capture() -> Registry {
    NODES.with(|nodes| nodes.borrow().clone())
}
pub(super) fn restore(state: &Registry) {
    NODES.with(|nodes| *nodes.borrow_mut() = state.clone());
}
pub(super) fn clear() {
    NODES.with(|nodes| *nodes.borrow_mut() = Registry::default());
}

#[cfg(any(test, feature = "test-support"))]
pub(super) fn len() -> usize {
    NODES.with(|nodes| nodes.borrow().len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Variable;

    /// A hash table's growth rehashes every stored conjunction. That must
    /// charge nothing, so each insertion charges the same work however the
    /// table has grown.
    #[test]
    fn filing_conjunctions_charges_the_same_work_as_the_table_grows() {
        let _session = crate::kernel::VerificationSession::enter();
        let conjunctions = (0..300)
            .map(|index| {
                Resource::star(
                    Resource::Parameter(Variable(1_007_500 + 2 * index)),
                    Resource::Parameter(Variable(1_007_501 + 2 * index)),
                )
            })
            .collect::<Vec<_>>();
        let mut filed = std::collections::HashSet::new();
        let charges = conjunctions
            .iter()
            .map(|conjunction| {
                let (inserted, work) = crate::instrumentation::measure_deterministic_work(|| {
                    filed.insert(conjunction.clone())
                });
                assert!(inserted);
                work
            })
            .collect::<Vec<_>>();
        assert!(
            charges.iter().all(|work| *work == charges[0]),
            "{charges:?}"
        );
    }
}
