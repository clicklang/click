// Scaling tests of `src/kernel/primitives/memory_equality_index/shape_points.rs`:
// deterministic work measured at several input sizes. Included into its
// `scaling_tests` module; see "Scaling tests" in `docs/internals/testing.md`.

use super::*;

/// A held iterated clause whose element base is a different term proven
/// equal to the required base is found through the base's class, and the
/// work does not grow with unrelated clauses held beside it. A base that is
/// not proven equal finds no clause.
#[test]
fn iterated_clause_at_an_equal_base_is_found_by_its_class() {
    let clause = |base: u64| {
        IteratedMemory::new(
            "cells",
            Address::symbolic(Variable(base)),
            4,
            1,
            0,
            1,
            crate::kernel::test_terms::int32_literal(0),
            crate::kernel::test_terms::int32_literal(8),
            IteratedGuard::new(
                Address::symbolic(Variable(988_000)),
                ProgramType::Int32,
                4,
                true,
                crate::kernel::test_terms::int32_literal(0),
            ),
        )
        .unwrap()
    };
    let owned = |base| ResourceFact::own(Resource::iterated(clause(base)));
    let mut samples = Vec::new();
    for size in [1_u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new().assume_proposition(Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(
                &Pointer::new(
                    Address::symbolic(Variable(988_001)),
                    ProgramType::Int32.ptr(),
                ),
                &Pointer::new(
                    Address::symbolic(Variable(988_002)),
                    ProgramType::Int32.ptr(),
                ),
            ),
            true,
        ));
        let mut resources =
            ResourceContext::new_with_equalities(&assumptions).unchecked_with_fact(owned(988_001));
        for index in 0..size {
            resources = resources.unchecked_with_fact(owned(989_000 + index));
        }
        resources.synchronize_memory_equalities(&assumptions);
        let ((found, missed), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                resources
                    .clone()
                    .without_fact(&owned(988_002), &assumptions),
                resources
                    .clone()
                    .without_fact(&owned(988_003), &assumptions),
            )
        });
        let residual = found.expect("the clause at the equal base");
        assert_eq!(residual.iter().count(), size as usize);
        assert!(missed.is_none(), "an unrelated base found a clause");
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 64),
        "iterated class lookup scanned held clauses: {samples:?}"
    );
}

#[test]
fn equal_pointer_view_lookup_is_independent_of_other_views() {
    let pointer = |base| Pointer::new(Address::symbolic(Variable(base)), ProgramType::UInt8.ptr());
    let view = |base| {
        ResourceFact::view_composite("text".into(), vec![ProgramValue::Pointer(pointer(base))])
    };
    let mut samples = Vec::new();
    for size in [1_u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new().assume_proposition(Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&pointer(1), &pointer(2)),
            true,
        ));
        let mut resources =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(1));
        for i in 0..size {
            resources = resources.unchecked_with_fact(view(10 + i));
        }
        resources.synchronize_memory_equalities(&facts);
        let expected = resources.indexed_view_witness(&view(1), &facts).unwrap();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                resources.indexed_view_witness(&view(2), &facts),
                Some(expected)
            );
            assert_eq!(resources.indexed_view_witness(&view(3), &facts), None);
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 64),
        "{samples:?}"
    );
}

/// A resource named by a value is found through that value's class: the work
/// grows neither with the others of its shape nor with the values proven equal
/// to it, and two in one class name no single owner.
#[test]
fn equal_value_owner_lookup_is_independent_of_other_owners_and_names() {
    let value = |index| crate::kernel::test_terms::int32_variable(index);
    let owned = |index| {
        ResourceFact::own_token(
            "slot".into(),
            vec![crate::kernel::test_terms::int32_variable_value(index)],
        )
    };
    let equal = |a, b| {
        Proposition::condition_is(
            crate::kernel::test_terms::root_condition::int32_equal(value(a), value(b)),
            true,
        )
    };
    let mut samples = Vec::new();
    for size in [1_u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        // The names of the held value: 1, 2, and `size` more.
        let mut facts = PureFactContext::new().assume_proposition(equal(1, 2));
        for index in 0..size {
            facts = facts.assume_proposition(equal(2, 1_000 + index));
        }
        let mut resources =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(owned(1));
        for index in 0..size {
            resources = resources.unchecked_with_fact(owned(10_000 + index));
        }
        // Two owners in one class.
        resources = resources
            .unchecked_with_fact(owned(3))
            .unchecked_with_fact(owned(4));
        let facts = facts
            .assume_proposition(equal(3, 5))
            .assume_proposition(equal(4, 5));
        resources.synchronize_memory_equalities(&facts);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let found = |index| {
                resources
                    .directly_supporting_owned_entry(&owned(index), &facts)
                    .map(|(_, fact)| fact.clone())
            };
            assert_eq!(found(2), Some(owned(1)));
            assert_eq!(found(1_000 + size - 1), Some(owned(1)));
            assert_eq!(found(6), None, "an unrelated value found an owner");
            assert_eq!(found(5), None, "two owners were chosen between");
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 64),
        "{samples:?}"
    );
}
