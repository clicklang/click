// Scaling tests of `src/kernel/primitives/resource_algebra.rs` (module `zero_quantity_graph_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

fn var(id: u64) -> KernelTerm {
    crate::kernel::test_terms::int32_variable(id)
}

fn required_term(quantity: KernelTerm) -> ResourceFact {
    ResourceFact::own_quantity(
        Resource::Composite {
            name: "zero-quantity".into(),
            arguments: Vec::new().into(),
        },
        crate::kernel::test_terms::stored(quantity),
    )
}

#[test]
fn quantity_query_work_is_indexed_over_separately_retained_units() {
    let assumptions = PureFactContext::new();
    let samples = [16_u32, 64, 256, 1024].map(|size| {
        let context = ResourceContext::new().unchecked_with_facts((0..size).map(|_| required(1)));
        let ((), work) = crate::persistent::measure_persistent_work(|| {
            assert!(context.satisfies_fact(&required(size), &assumptions));
            assert!(!context.satisfies_fact(&required(size + 1), &assumptions));
        });
        work
    });
    assert!(samples[0] > 0, "{samples:?}");
    for (index, work) in samples.iter().enumerate() {
        assert!(*work <= samples[0] + 16 * index, "{samples:?}");
    }
}

#[test]
fn member_observation_uses_one_exact_population_key() {
    let assumptions = PureFactContext::new();
    let sample = |held: u32, unrelated: u32| {
        let others = (0..unrelated).map(|index| {
            ResourceFact::own(Resource::Composite {
                name: format!("other-{index}"),
                arguments: Vec::new().into(),
            })
        });
        let one = required(1);
        let units = (0..held).map(|_| one.clone());
        let view = ResourceFact::View(one.resource().clone());
        let context =
            ResourceContext::new().unchecked_with_facts(others.chain(units).chain([view]));
        let (((), work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(context.holds_member_quantity(&required(held), &assumptions));
                assert!(!context.holds_member_quantity(&required(held + 1), &assumptions));
            })
        });
        (work, persistent)
    };
    let sizes = [8, 32, 128, 512];
    for samples in [sizes.map(|n| sample(n, 1)), sizes.map(|n| sample(2, n))] {
        assert!(samples[0].0 > 0 && samples[0].1 > 0, "{samples:?}");
        for pair in samples.windows(2) {
            assert!(pair[1].0 <= pair[0].0 + 4, "{samples:?}");
            assert!(pair[1].1 <= pair[0].1 + 32, "{samples:?}");
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn zero_ownership_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(
                crate::kernel::test_terms::root_condition::int32_equal(var(index), var(index + 1)),
                true,
            );
        }
        context = context.assume_condition_field(
            crate::kernel::test_terms::root_condition::int32_equal(
                var(size),
                crate::kernel::test_terms::int32_literal(0),
            ),
            true,
        );
        let empty = ResourceContext::new();
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                assert!(empty.satisfies_fact(&required_term(var(index)), &context));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 300 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn merged_unit_consumption_is_flat_in_unrelated_resources() {
    let assumptions = PureFactContext::new();
    let one = required(1);
    let two = required(2);
    let unrelated = |index: u32| {
        ResourceFact::own_quantity(
            Resource::Composite {
                name: format!("unrelated-{index}"),
                arguments: Vec::new().into(),
            },
            crate::kernel::StoredMachineTerm::from(1),
        )
    };
    let samples = [16_u32, 64, 256, 1024].map(|size| {
        let context = ResourceContext::new()
            .unchecked_with_facts((0..size).map(unrelated).chain([one.clone(), one.clone()]));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                context
                    .clone()
                    .without_fact_delaying_normalization(&two, &assumptions)
                    .is_some()
            );
        });
        work
    });
    assert!(samples[0] > 0, "{samples:?}");
    for work in samples {
        assert!(work <= samples[0], "{samples:?}");
    }
}

#[test]
fn containment_of_a_symbolic_unit_ignores_other_quantity_facts() {
    use crate::kernel::test_terms::root_condition::int32_equal;

    for related in [false, true] {
        let samples = [4_u64, 16, 64].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let mut facts = PureFactContext::new();
            for i in 1..=size {
                let other = if related { var(0) } else { var(size + i) };
                facts = facts.assume_condition_field(int32_equal(var(i), other), true);
            }
            let parent = ResourceFact::own_composite("bag".into(), Vec::new());
            let child = required_term(var(0));
            let state = crate::kernel::ExecutionState::new().description();
            let _scope = facts.enter_id_scope();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                child.containment_in(parent.resource(), &[], &state, &facts)
            });
            assert!(matches!(result, Some(Proposition::Implies(_, _))));
            work
        });
        assert!(samples[0] > 0, "{samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 16),
            "{related}: {samples:?}"
        );
    }
}
