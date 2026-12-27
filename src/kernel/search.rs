//! Proof discovery, separate from explicit proof operations.
//!
//! This behavior-preserving boundary is a namespace parameterized by the
//! existing context. Search borrows that context and returns ordinary proof
//! successors/evidence; it owns no second proof state. The Surface crate owns
//! the adapters that need source spellings. Remaining callers are inventoried by the
//! build-time dependency manifest.
use std::marker::PhantomData;

pub struct ProofSearch<P: ?Sized> {
    _context: PhantomData<fn(&P)>,
}

mod permission;
pub mod proposition_search;
pub mod store_separation;
pub(crate) use permission::SearchPermission;

pub fn disjunction_candidates(
    context: &crate::kernel::PureFactContext,
) -> impl Iterator<Item = &crate::kernel::Proposition> {
    context.disjunction_fact_propositions(SearchPermission::new())
}

/// Select a written case split only when each arm excludes the queried word
/// literal. Replay checks each branch using its own order premise.
pub fn word_order_cases_exclude(
    goal: &crate::kernel::Proposition,
    source: &crate::kernel::Proposition,
) -> bool {
    use crate::kernel::proof::arithmetic_special::word_order_excludes_literal;
    match source {
        crate::kernel::Proposition::Or(left, right) => [left, right]
            .into_iter()
            .all(|case| word_order_excludes_literal(goal, case)),
        _ => false,
    }
}

/// Enumerate universal premises only while planning an expandable proof.
pub fn universal_candidates(
    facts: &crate::kernel::proof::PureFactStore,
) -> impl Iterator<Item = &crate::kernel::Proposition> {
    facts.universal_facts_for_search(SearchPermission::new())
}

#[cfg(any(test, feature = "test-support"))]
mod operation_guard;
#[cfg(any(test, feature = "test-support"))]
pub use operation_guard::{FastOperationScope, record_discovery};

/// Select explicit implication sources from the consequent's indexed bucket.
pub fn implication_candidates(
    facts: &crate::kernel::proof::PureFactStore,
    goal: &crate::kernel::Proposition,
) -> Vec<crate::kernel::Proposition> {
    facts.implication_sources_for_search(goal, SearchPermission::new())
}

/// Whether a separation stated of `left` and `right`, or of what contains one
/// of them, proves theirs. A resource folded again is separate from what it was
/// stated to be before, and planning need not relate the goal to other
/// separations.
pub fn separation_follows_from_stated(
    context: &crate::kernel::PureFactContext,
    left: &crate::kernel::Resource,
    right: &crate::kernel::Resource,
) -> bool {
    #[cfg(any(test, feature = "test-support"))]
    record_discovery("separation_follows_from_stated");
    context.stated_separation_premises(left, right).is_some()
}

/// Assumed `contains` facts leading from `parent` to `child`, for planning to
/// cite one link at a time.
pub fn resource_contains_chain(
    context: &crate::kernel::PureFactContext,
    parent: &crate::kernel::Resource,
    child: &crate::kernel::Resource,
) -> Option<Vec<crate::kernel::Proposition>> {
    #[cfg(any(test, feature = "test-support"))]
    record_discovery("resource_contains_chain");
    context.resource_contains_chain(SearchPermission::new(), parent, child)
}

/// Project only disjunctions connected to the requested fact. Search, rather
/// than the simple checker, owns enumeration of a potentially growing bucket.
pub fn connected_disjunction_candidates(
    context: &crate::kernel::PureFactContext,
    goal: &crate::kernel::Proposition,
) -> Vec<crate::kernel::Proposition> {
    #[cfg(any(test, feature = "test-support"))]
    record_discovery("connected_disjunction_candidates");
    let keys = crate::kernel::reasoning::variable_collection::collect_atomic_connection_keys(goal);
    let mut seen = std::collections::HashSet::new();
    let mut selected = Vec::new();
    for key in keys {
        for source in context.disjunctions_connected_to(&key) {
            crate::instrumentation::record_deterministic_work(1);
            if seen.insert(source as *const crate::kernel::Proposition) {
                selected.push(source.clone());
                if selected.len() == 64 {
                    return selected;
                }
            }
        }
    }
    selected
}

/// Probe a load equality bridge over a bounded prefix of indexed candidates.
pub fn load_equality_candidates(
    facts: &crate::kernel::proof::PureFactStore,
    goal: &crate::kernel::Proposition,
    limit: usize,
) -> Vec<crate::kernel::Proposition> {
    let candidates = facts.load_equality_candidates_for_solve(goal, limit, SearchPermission::new());
    if !candidates.is_empty()
        && crate::kernel::proof::fact_reasoning::plan_load_variable_bridge(
            goal,
            &candidates,
            facts.assumptions(),
        )
    {
        candidates
    } else {
        Vec::new()
    }
}

#[cfg(test)]
mod contains_chain_scaling_tests {
    include!("../scaling_tests/kernel/search/contains_chain.rs");
}
