// Scaling tests of `src/kernel/primitives/opened_extent.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::primitives::{Address, ResourceContext, SymbolicMemory, Variable};
use crate::kernel::test_terms as t;

fn named(index: u64) -> Resource {
    Resource::Composite {
        name: format!("opened_{index:05}"),
        arguments: Vec::<crate::kernel::AlgebraicValue>::new().into(),
    }
}

/// A body of `clauses` ranges of `length` words, each in its own object.
fn body(clauses: u64, length: u32) -> Vec<ResourceFact> {
    (0..clauses)
        .map(|index| {
            let base = Address::symbolic(Variable(810_000 + index));
            ResourceFact::own_memory(t::int32_literal_range(base, 0, length as _))
        })
        .collect()
}

fn holding(unrelated: u64) -> ExecutionState {
    let held = (0..unrelated).map(named);
    ExecutionState::new()
        .with_memory(SymbolicMemory::new())
        .with_resource_context(
            ResourceContext::new().unchecked_with_facts(held.map(ResourceFact::own)),
        )
}

/// One step that writes a cell no held resource owns.
fn write(state: &ExecutionState, index: u64) -> ExecutionState {
    let mut after = state.clone().with_memory(state.memory().clone().store(
        Address::symbolic(Variable(910_000 + index)),
        t::int32_literal_value(1),
    ));
    after.continue_held_since(state);
    after
}

/// The work to open resource 1 and to fold it after a write, and what the fold
/// says, when the body has `clauses` ranges and `other` resources were opened
/// before.
fn open_and_fold(clauses: u64, unrelated: u64, lengths: (u32, u32)) -> (usize, usize, usize) {
    let facts = PureFactContext::new();
    let before = holding(unrelated.max(3));
    let mut opened = before.clone();
    for other in 2..unrelated {
        opened.remember_opened_extent(&before, &named(other), &body(1, 1), &[]);
    }
    let exposed = body(clauses, lengths.0);
    let ((), opening) = crate::instrumentation::measure_deterministic_work(|| {
        opened.remember_opened_extent(&before, &named(1), &exposed, &[])
    });
    let written = write(&opened, 0);
    let mut folded = written.clone();
    let given_back = body(clauses, lengths.1);
    let (kept, folding) = crate::instrumentation::measure_deterministic_work(|| {
        folded.extents_kept_since_opened(&written, &named(1), &given_back, &[], &facts)
    });
    (opening, folding, kept.len())
}

#[test]
fn comparing_an_opened_body_costs_the_body_alone() {
    let _session = crate::kernel::VerificationSession::enter();
    let by_body = [4, 16, 64].map(|clauses| open_and_fold(clauses, 16, (4, 4)));
    let by_frame = [16, 64, 256].map(|unrelated| open_and_fold(8, unrelated, (4, 4)));
    for (opening, folding, kept) in by_body.into_iter().chain(by_frame) {
        assert!(opening > 0 && folding > 0);
        assert_eq!(kept, 2, "an equal body is contained both ways");
    }
    for pair in by_body.windows(2) {
        assert!(pair[1].0 <= 5 * pair[0].0, "openings: {by_body:?}");
        assert!(pair[1].1 <= 5 * pair[0].1, "folds: {by_body:?}");
    }
    // A lookup may grow by a few probes per doubling.
    for pair in by_frame.windows(2) {
        assert!(pair[1].0 <= pair[0].0 + 48, "openings: {by_frame:?}");
        assert!(pair[1].1 <= pair[0].1 + 48, "folds: {by_frame:?}");
    }
}

#[test]
fn a_grown_or_shrunk_body_is_contained_one_way_only() {
    let _session = crate::kernel::VerificationSession::enter();
    // A grown one is also contained in its parts.
    assert_eq!(open_and_fold(4, 4, (4, 5)).2, 2);
    assert_eq!(open_and_fold(4, 4, (5, 4)).2, 1);
}

#[test]
fn a_join_forgets_an_opening_only_one_arm_made() {
    let _session = crate::kernel::VerificationSession::enter();
    let before = write(&holding(3), 0);
    let facts = PureFactContext::new();
    let mut opened = before.clone();
    opened.remember_opened_extent(&before, &named(1), &body(2, 4), &[]);
    let kept = |state: &ExecutionState| {
        let later = write(state, 9);
        let mut folded = later.clone();
        folded.extents_kept_since_opened(&later, &named(1), &body(2, 4), &[], &facts)
    };
    assert_eq!(kept(&opened).len(), 2);
    for arms in [[&opened, &before], [&before, &opened]] {
        let mut joined = write(&before, 5);
        joined.join_held_since(&arms);
        assert!(kept(&joined).is_empty());
    }
}

#[test]
fn a_resource_opened_again_and_again_is_found_by_any_description() {
    let _session = crate::kernel::VerificationSession::enter();
    let facts = PureFactContext::new();
    // Held at no program point, so every opening after the first is unnamed.
    let resource = named(9);
    let key = opened_key(&resource).unwrap();
    let samples = [16usize, 64, 256].map(|times| {
        let mut state = holding(3);
        let mut before = state.clone();
        for index in 0..=times {
            state.remember_opened_extent(&before, &resource, &body(2, 4), &[]);
            let written = write(&state, index as u64);
            state = written.clone();
            state.extents_kept_since_opened(&written, &resource, &body(2, 4), &[], &facts);
            before = state.clone();
        }
        let record = state.opened_extent(&key).unwrap();
        assert_eq!(record.reopened.len(), times);
        let folded = &record.folded.as_ref().unwrap().resource;
        assert!(record.relates(&record.resource, folded));
        record
            .reopened
            .iter()
            .map(|earlier| {
                assert!(record.relates(earlier, folded) && record.relates(folded, earlier));
                record.reopened.lookup_comparisons(earlier)
            })
            .max()
            .unwrap()
    });
    // One ordered lookup: at most two levels more per doubling.
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 4),
        "{samples:?}"
    );
}
