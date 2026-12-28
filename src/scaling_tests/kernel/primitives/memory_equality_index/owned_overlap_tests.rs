use super::*;

#[test]
fn containing_owner_lookup_does_not_walk_nested_predecessors() {
    let mut samples = Vec::new();
    for count in [4_u32, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let base = at(7_001);
        let containing = owner(base.clone(), 0, 1_000_000);
        let frame = ResourceContext::new()
            .unchecked_with_fact(containing.clone())
            .unchecked_with_facts((0..count).map(|i| owner(base.clone(), 2 + 2 * i, 3 + 2 * i)));
        let query = owner(base, 8 + 2 * count, 9 + 2 * count);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let _fast =
                crate::kernel::search::FastOperationScope::enter("cold containing owner lookup");
            frame.constant_owned_overlap(&query, &facts)
        });
        assert!(matches!(result, ConstantOwnedOverlap::Overlap(_)));
        let removed = frame
            .clone()
            .without_exact_representation(&containing)
            .unwrap();
        assert!(matches!(
            removed.constant_owned_overlap(&query, &facts),
            ConstantOwnedOverlap::Clear
        ));
        assert!(matches!(
            frame.constant_owned_overlap(&query, &facts),
            ConstantOwnedOverlap::Overlap(_)
        ));
        assert!(frame.memory_equalities.lock().unwrap().published.is_none());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "nested intervals: {samples:?}"
    );
}

#[test]
fn recording_expansions_keeps_the_ownership_boundary_current() {
    // A folded owner may be opened and repacked repeatedly without changing
    // the surrounding memory. Only the producer advances its index. Returning
    // another owner must not need to traverse the earlier expansion entries.
    let samples = [4, 16, 64].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&at(8_011), &at(8_010)),
            true,
        );
        let support = ResourceFact::own_composite("record".into(), Vec::new());
        let mut frame = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(owner(at(8_010), 0, 1))
            .unchecked_with_fact(owner(at(8_010), 8, 9))
            .unchecked_with_fact(support.clone());
        for _ in 0..count {
            frame = frame.with_cached_supported_expansion(&support, vec![support.clone()]);
        }
        let returned = owner(at(8_011), 1, 8);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            frame.owned_boundary_overlap(&returned, &facts)
        });
        assert!(matches!(result, ConstantOwnedOverlap::Clear));
        assert!(matches!(
            frame.owned_boundary_overlap(&owner(at(8_011), 7, 9), &facts),
            ConstantOwnedOverlap::Overlap(_)
        ));
        work
    });
    assert!(samples.iter().all(|w| *w == samples[0]), "{samples:?}");
}
