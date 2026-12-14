use crate::kernel::test_terms::{
    conditions, int32_add, int32_literal, int32_variable, int64_literal, machine_variable, view,
};

#[test]
fn strict_upper_bound_queries_do_not_scan_condition_side_buckets() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id| int32_variable(940_000 + id);
        let mut facts = PureFactContext::new();
        for index in 1..=size {
            facts = facts
                .assume_condition_field(conditions::signed_less_than(var(index), var(0)), true);
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(!facts.has_exact_strict_upper_bound_view(view(&var(0))));
            }
        });
        samples.push(work);
    }
    eprintln!("strict upper side-bucket misses: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn constant_interval_queries_do_not_scan_symbolic_side_bounds() {
    for unsigned in [false, true] {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let var = |id| int32_variable(950_000 + id);
            let order = |a, b| {
                if unsigned {
                    conditions::unsigned_less_equal(a, b)
                } else {
                    conditions::signed_less_equal(a, b)
                }
            };
            let mut facts = PureFactContext::new();
            for index in 1..=size {
                facts = facts.assume_condition_field(order(var(0), var(index)), true);
            }
            facts = facts
                .assume_condition_field(order(int32_literal(0), var(0)), true)
                .assume_condition_field(order(var(0), int32_literal(100)), true);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    let interval = facts.indexed_constant_interval_view(view(&var(0)), unsigned);
                    assert_eq!(interval, Some((0, 100)));
                }
            });
            samples.push(work);
        }
        eprintln!("constant interval unsigned={unsigned}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 16),
            "{samples:?}"
        );
    }
}

#[test]
fn direct_order_extrema_preserve_truth_formats_and_branch_isolation() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = int32_variable(951_000);
    let upper = conditions::signed_greater_equal(x.clone(), int32_literal(100));
    let lower = conditions::signed_less_than(x.clone(), int32_literal(10));
    let parent = PureFactContext::new()
        .assume_condition_field(upper.clone(), false)
        .assume_condition_field(lower, false);
    assert_eq!(
        parent.indexed_constant_interval_view(view(&x), false),
        Some((10, 99))
    );
    assert!(parent.has_exact_strict_upper_bound_view(view(&x)));
    assert_eq!(parent.indexed_constant_interval_view(view(&x), true), None);
    let tighter = conditions::signed_less_equal(x.clone(), int32_literal(80));
    let child = parent.clone().assume_condition_field(tighter.clone(), true);
    assert_eq!(
        child.indexed_constant_interval_view(view(&x), false),
        Some((10, 80))
    );
    assert_eq!(
        parent.indexed_constant_interval_view(view(&x), false),
        Some((10, 99))
    );
}

#[test]
fn growing_constant_bound_buckets_keep_extrema_and_update_cost_indexed() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int32_variable(952_000);
        let mut facts = PureFactContext::new();
        for bound in 1..=size {
            facts = facts.assume_condition_field(
                conditions::signed_less_than(x.clone(), int32_literal(bound + 100)),
                true,
            );
        }
        let ((_, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    assert_eq!(
                        facts.indexed_constant_interval_view(view(&x), false),
                        Some((i64::from(i32::MIN), 100))
                    );
                    assert!(facts.has_exact_strict_upper_bound_view(view(&x)));
                }
                let mut index = facts.checked_order_bounds.clone();
                index.adjust(
                    &conditions::signed_less_than(x.clone(), int32_literal(50)),
                    true,
                );
                assert_eq!(
                    index.interval_view(view(&x), false),
                    Some((i64::from(i32::MIN), 49))
                );
            })
        });
        samples.push((work, persistent));
    }
    assert!(
        samples.iter().all(|s| s.0 <= samples[0].0 + 16),
        "{samples:?}"
    );
    assert!(samples[2].1 <= samples[0].1 * 3 + 32, "{samples:?}");
}

#[test]
fn equality_queries_do_not_scan_shared_endpoint_buckets() {
    for query in 0..3 {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let var = |id| int32_variable(970_000 + id);
            let mut facts = PureFactContext::new();
            for index in 1..=size {
                facts = facts.assume_condition_field(
                    conditions::signed_less_equal(var(0), var(index)),
                    true,
                );
            }
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    match query {
                        0 => {
                            assert!(!facts.range_facts_force_equal_views(
                                view(&var(0)),
                                view(&int32_literal(0))
                            ))
                        }
                        1 => {
                            assert_eq!(facts.signed_constant_known_equal_view(view(&var(0))), None)
                        }
                        _ => assert!(
                            !facts.has_anchored_bitvector_equality_fact_for_memory_resolution(
                                view(&var(0)),
                                view(&var(size + 1))
                            )
                        ),
                    }
                }
            });
            samples.push(work);
        }
        eprintln!("equality bucket query={query}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "query={query}: {samples:?}"
        );
    }
}

#[test]
fn interval_queries_do_not_walk_symbolic_order_components() {
    for branching in [false, true] {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let var = |id| int32_variable(971_000 + id);
            let mut facts = PureFactContext::new().assume_condition_field(
                conditions::signed_less_equal(int32_literal(0), var(0)),
                true,
            );
            for index in 1..=size {
                facts = facts.assume_condition_field(
                    conditions::signed_less_equal(
                        var(if branching { 0 } else { index - 1 }),
                        var(index),
                    ),
                    true,
                );
            }
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    assert_eq!(
                        facts.signed_interval_view(view(&var(0))),
                        Some((0, i64::from(i32::MAX)))
                    );
                }
            });
            samples.push(work);
        }
        eprintln!("symbolic interval branching={branching}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "branching={branching}: {samples:?}"
        );
    }
}

#[test]
fn equality_class_hits_and_anchored_misses_stay_indexed() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id| int32_variable(972_000 + id);
        let mut facts = PureFactContext::new();
        for index in 1..=size {
            facts = facts.assume_condition_field(conditions::int32_equal(var(0), var(index)), true);
        }
        facts = facts
            .assume_condition_field(conditions::int32_equal(var(size), int32_literal(7)), true);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert_eq!(
                    facts.signed_constant_known_equal_view(view(&var(0))),
                    Some(7)
                );
                assert_eq!(facts.signed_interval_view(view(&var(0))), Some((7, 7)));
                assert!(
                    facts.has_anchored_bitvector_equality_fact_for_memory_resolution(
                        view(&var(0)),
                        view(&var(1))
                    )
                );
                assert!(
                    !facts.has_anchored_bitvector_equality_fact_for_memory_resolution(
                        view(&var(0)),
                        view(&var(size + 1))
                    )
                );
            }
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn contiguous_exclusion_queries_skip_runs_and_preserve_branches() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int32_variable(973_000);
        let mut halves = PureFactContext::new()
            .assume_condition_field(
                conditions::signed_less_equal(int32_literal(0), x.clone()),
                true,
            )
            .assume_condition_field(
                conditions::signed_less_equal(x.clone(), int32_literal(size)),
                true,
            );
        // Insert the two halves in opposite orders, joining the runs at the end.
        for value in (0..size / 2).chain((size / 2 + 1..size).rev()) {
            halves = halves.assume_condition_field(
                conditions::int32_equal(x.clone(), int32_literal(value)),
                false,
            );
        }
        let joining = conditions::int32_equal(x.clone(), int32_literal(size / 2));
        let facts = halves.clone().assume_condition_field(joining, false);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(facts.range_facts_force_equal_views(view(&x), view(&int32_literal(size))));
                assert_eq!(
                    facts.signed_interval_past_exclusions_view(view(&x)),
                    Some((i64::from(size), i64::from(size)))
                );
            }
        });
        samples.push(work);
        assert_eq!(
            halves.signed_interval_past_exclusions_view(view(&x)),
            Some((i64::from(size / 2), i64::from(size)))
        );
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn excluded_runs_keep_widths_separate() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(974_000);
    let x = machine_variable(MachineIntegerType::Int32, variable);
    let forward = conditions::int32_equal(x.clone(), int32_literal(0));
    let reverse = conditions::int32_equal(int32_literal(0), x.clone());
    let mut index = checked_scalar_facts::CheckedScalarFacts::default();
    index.adjust(&forward, false);
    index.adjust(&reverse, false);
    assert_eq!(index.past_exclusions(view(&x), 0, 3), (1, 3));
    let mut index = checked_scalar_facts::CheckedScalarFacts::default();
    let wide = conditions::int64_equal(
        machine_variable(MachineIntegerType::Int64, variable),
        int64_literal(0),
    );
    index.adjust(&wide, false);
    assert_eq!(index.past_exclusions(view(&x), 0, 3), (0, 3));
}

#[test]
fn constant_equality_evidence_does_not_enumerate_symbolic_bounds() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id| int32_variable(975_000 + id);
        let mut facts = PureFactContext::new();
        for index in 1..=size {
            facts = facts
                .assume_condition_field(conditions::signed_less_equal(var(0), var(index)), true);
        }
        let (_, miss_work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                facts
                    .singleton_constant_equality_evidence(Variable(975_000))
                    .is_none()
            );
        });
        let facts = facts
            .assume_condition_field(
                conditions::signed_less_equal(int32_literal(7), var(0)),
                true,
            )
            .assume_condition_field(
                conditions::signed_less_equal(var(0), int32_literal(7)),
                true,
            );
        let (_, hit_work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                facts
                    .singleton_constant_equality_evidence(Variable(975_000))
                    .map(|v| v.0),
                Some(7)
            );
        });
        samples.push((miss_work, hit_work));
    }
    assert!(
        samples
            .iter()
            .all(|work| work.0 <= samples[0].0 + 32 && work.1 <= samples[0].1 + 32),
        "{samples:?}"
    );
}

#[test]
fn graph_questions_keep_shared_predicates_cold_and_ignore_unrelated_bounds() {
    use crate::kernel::KernelTermExport;

    let sample = |depth, unrelated| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut facts = PureFactContext::new();
        for i in 0..unrelated {
            let bound =
                conditions::signed_less_than(int32_variable(957_000 + i), int32_literal(42));
            facts = facts.assume_condition_field(bound, true);
        }
        facts.condition_difference_graph();
        let mut operand = int32_variable(958_000);
        for _ in 0..depth {
            operand = int32_add(operand.clone(), operand);
        }
        let other = int32_variable(958_001);
        let comparison = conditions::signed_less_than(operand.clone(), other.clone());
        let overflow = conditions::overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            &operand,
            &other,
        );
        let exports = KernelTermExport::machine_export_count();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for condition in [&comparison, &overflow] {
                assert_eq!(facts.stored_difference_decision(condition), None);
            }
        });
        for condition in [&comparison, &overflow] {
            assert!(
                condition
                    .producer_view()
                    .root()
                    .cached_predicate_operands()
                    .is_none()
            );
        }
        assert!(!operand.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work
    };

    let costs = [8, 32, 128, 512].map(|depth| sample(depth, 0));
    assert!(costs[0] > 0);
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 4 * pair[0] + 64),
        "{costs:?}"
    );
    let adjacent = [4, 16, 64, 256].map(|size| sample(32, size));
    assert!(
        adjacent.iter().all(|work| *work <= adjacent[0] + 32),
        "{adjacent:?}"
    );
}
