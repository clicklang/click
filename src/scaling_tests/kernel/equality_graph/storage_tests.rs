// Scaling tests of `src/kernel/equality_graph/storage_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn automatic_storage_lookup_does_not_walk_alias_history() {
    let root = Address::symbolic(Variable(896_100));
    let storage = Address::new(
        AddressBase::AutomaticLocal {
            binding: crate::kernel::LocalBindingId::new(
                crate::kernel::LocalFunctionId::new(Some("indexed.c".into()), "f".into()),
                false,
                0,
                Some("indexed".into()),
            ),
            instance: crate::kernel::LocalStorageInstance::Implicit,
        },
        AddressOffset::constant(0),
    );
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut facts = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&root.clone(), &storage.clone()),
            true,
        );
        for id in 1..=size {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &root.clone(),
                    &Address::symbolic(Variable(897_000 + id)),
                ),
                true,
            );
        }
        let query = Address::symbolic(Variable(897_000 + size)).offset_by_bytes(8);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                facts.equality_graph.storage_address(&query),
                storage.offset_by_bytes(8)
            );
            assert_eq!(
                facts.equality_graph.local_slot_alias_blocks(&query),
                vec![storage.base.clone()]
            );
        });
        samples.push(work);
    }
    assert!(
        samples[3] <= samples[0] + 40,
        "storage query walked the equality history: {samples:?}"
    );
}

#[test]
fn declared_alignment_lookup_does_not_walk_alias_history() {
    let root = Address::symbolic(Variable(899_100));
    let mut work = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut facts = PureFactContext::new();
        for id in 1..=size {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &root.clone(),
                    &Address::symbolic(Variable(900_000 + id)),
                ),
                true,
            );
        }
        // Register after all equality merges as well as before them above.
        facts = facts
            .assume_condition_field(StoredConditionTerm::pointer_aligned(root.clone(), 16), true);
        let query = Address::symbolic(Variable(900_000 + size)).offset_by_bytes(8);
        let (_, units) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                facts.decide_boolean_operand(
                    StoredConditionTerm::pointer_aligned(query.clone(), 8).producer_view()
                ),
                Some(true)
            );
            assert_eq!(
                facts.decide_boolean_operand(
                    StoredConditionTerm::pointer_aligned(query, 16).producer_view()
                ),
                Some(false)
            );
        });
        work.push(units);
    }
    assert!(
        work[3] <= work[0] + 80,
        "alignment walked aliases: {work:?}"
    );
}

#[test]
fn stated_pointers_are_found_by_class_without_a_scan() {
    let pointer = |id: u64| Address::symbolic(Variable(id));
    let equal = |facts: PureFactContext, left: &Address, right: &Address| {
        facts.assume_condition_field(StoredConditionTerm::address_equal(left, right), true)
    };
    let mut unrelated = Vec::new();
    let mut related = Vec::new();
    let mut merges = Vec::new();
    for size in [16u64, 64, 256] {
        let root = pointer(901_000);
        let lookup = |facts: &PureFactContext, expected: usize| {
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let mut classes = Default::default();
                let found = facts.stated_pointers_in_new_class(&root, &mut classes);
                assert_eq!(found.len(), expected);
                // The class is read once, whichever member asks again.
                let again = facts.stated_pointers_in_new_class(&found[1], &mut classes);
                assert!(again.is_empty());
            });
            work
        };
        // Equalities in other classes.
        let mut facts = equal(PureFactContext::new(), &root, &pointer(901_001));
        for id in 0..size {
            facts = equal(facts, &pointer(902_000 + id), &pointer(904_000 + id));
        }
        unrelated.push(lookup(&facts, 2));
        // One class that grows by a fresh pointer at a time.
        let (facts, work) = crate::instrumentation::measure_deterministic_work(|| {
            (0..size).fold(PureFactContext::new(), |facts, id| {
                equal(facts, &root, &pointer(906_000 + id))
            })
        });
        related.push(lookup(&facts, size as usize + 1));
        merges.push(work);
    }
    assert!(
        unrelated.windows(2).all(|pair| pair[1] <= pair[0] + 8),
        "other classes changed the lookup: {unrelated:?}"
    );
    assert!(
        related.windows(2).all(|pair| pair[1] <= pair[0] * 5),
        "a lookup is not linear in its class: {related:?}"
    );
    assert!(
        merges.windows(2).all(|pair| pair[1] <= pair[0] * 6),
        "growing a class moved its larger side: {merges:?}"
    );
}
