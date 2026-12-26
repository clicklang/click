// Scaling tests of `src/kernel/assumptions/condition_reasoning/overflow_intervals.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::test_terms::{
    binary_root, int32_literal, int32_var, int64_literal, int64_var, legacy_cast, root_condition,
    uint32_literal, uint32_var, uint64_literal, uint64_var, view,
};
use crate::kernel::{MachineIntegerType, OverflowOperation};

#[test]
fn equal_value_interval_queries_scale_with_delta_and_skip_unrelated_facts() {
    let mut works = Vec::new();
    for size in [32u64, 64, 128] {
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let root = int32_var(Variable(200_000 + size * 10));
            let mut facts = PureFactContext::new()
                .assume_condition_field(
                    root_condition::signed_greater_equal(root.clone(), int32_literal(0)),
                    true,
                )
                .assume_condition_field(
                    root_condition::signed_less_equal(root.clone(), int32_literal(100)),
                    true,
                );
            PureFactContext::reset_signed_interval_fallback_fact_visits();
            for index in 0..size {
                let alias = int32_var(Variable(300_000 + size * 10 + index));
                let unrelated = int32_var(Variable(400_000 + size * 10 + index));
                facts = facts
                    .assume_condition_field(
                        root_condition::signed_less_equal(unrelated, int32_literal(1000)),
                        true,
                    )
                    .assume_condition_field(
                        root_condition::int32_equal(root.clone(), alias.clone()),
                        true,
                    );
                assert_eq!(facts.signed_interval_view(view(&alias)), Some((0, 100)));
            }
            assert_eq!(PureFactContext::signed_interval_fallback_fact_visits(), 0);
        });
        assert!(work < 1000 * size as usize, "size={size}, work={work}");
        works.push(work);
    }
    assert!(
        works[2] < 6 * works[0],
        "interval lookup work grew too fast: {works:?}"
    );
}

/// An implicit order chain is not searched. An explicit endpoint bound
/// restores the interval without changing query cost as either component grows.
#[test]
fn order_chain_interval_requires_explicit_endpoint_bound() {
    let chain_context = |length: u64, unrelated: u64| {
        let mut assumptions = PureFactContext::new();
        for index in 0..unrelated {
            let a = int32_var(Variable(97_000 + 2 * index));
            let b = int32_var(Variable(97_001 + 2 * index));
            assumptions = assumptions
                .assume_condition_field(root_condition::signed_less_equal(a, b.clone()), true)
                .assume_condition_field(
                    root_condition::signed_less_than(b, int32_literal(50)),
                    true,
                );
        }
        let link = |index: u64| int32_var(Variable(98_000 + index));
        assumptions = assumptions.assume_condition_field(
            root_condition::signed_less_equal(int32_literal(0), link(0)),
            true,
        );
        for index in 0..length {
            assumptions = assumptions.assume_condition_field(
                root_condition::signed_less_equal(link(index), link(index + 1)),
                true,
            );
        }
        assumptions = assumptions.assume_condition_field(
            root_condition::signed_less_than(link(length), int32_literal(1000)),
            true,
        );
        (assumptions, link(0))
    };
    let measure = |length: u64, unrelated: u64| {
        let (assumptions, start) = chain_context(length, unrelated);
        let (bound, work) = crate::instrumentation::measure_deterministic_work(|| {
            assumptions.signed_interval_view(view(&start))
        });
        assert_eq!(bound, Some((0, i64::from(i32::MAX))));
        let explicit = assumptions.assume_condition_field(
            root_condition::signed_less_than(start.clone(), int32_literal(1000)),
            true,
        );
        let (bound, explicit_work) = crate::instrumentation::measure_deterministic_work(|| {
            explicit.signed_interval_view(view(&start))
        });
        assert_eq!(bound, Some((0, 999)));
        (work, explicit_work)
    };
    let samples = [8, 32, 128].map(|size| measure(size, size));
    assert!(
        samples
            .iter()
            .all(|work| work.0 <= samples[0].0 + 32 && work.1 <= samples[0].1 + 32),
        "{samples:?}"
    );
}

#[test]
fn int64_guard_work_is_independent_of_unrelated_facts() {
    let n = int64_var(Variable(95_111));
    let d = int64_var(Variable(95_112));
    let constant = int64_literal;
    let mut work_counts = Vec::new();
    for size in [8, 32, 128, 512] {
        let mut facts = PureFactContext::new();
        for index in 0..size {
            facts = facts.assume_condition_field(
                root_condition::int64_signed_less_equal(
                    int64_var(Variable(96_000 + index)),
                    constant(123),
                ),
                true,
            );
        }
        facts = facts
            .assume_condition_field(root_condition::int64_equal(n.clone(), constant(7)), true)
            .assume_condition_field(
                root_condition::int64_signed_greater_than(d.clone(), constant(0)),
                true,
            );
        let (answers, work) = crate::instrumentation::measure_deterministic_work(|| {
            [
                facts.decide_boolean_operand(
                    StoredConditionTerm::int64_signed_divide_overflows(&n, &d).producer_view(),
                ),
                facts.decide_boolean_operand(
                    StoredConditionTerm::int64_signed_multiply_overflows(&n, &constant(2))
                        .producer_view(),
                ),
                facts.decide_boolean_operand(
                    StoredConditionTerm::int64_signed_subtract_overflows(&n, &n).producer_view(),
                ),
            ]
        });
        assert_eq!(answers, [Some(false); 3]);
        work_counts.push(work);
    }
    assert!(
        work_counts.iter().all(|work| *work == work_counts[0]),
        "{work_counts:?}"
    );
    assert!(work_counts[0] > 0);
}

#[test]
fn int64_zero_alias_addition_and_subtraction_are_safe_and_indexed() {
    let x = int64_var(Variable(96_001));
    let zero = int64_var(Variable(96_002));
    let constant = int64_literal;
    let mut baseline_work = None;
    for population in [8u64, 32, 128, 512] {
        let mut facts = PureFactContext::new()
            .assume_condition_field(root_condition::int64_equal(zero.clone(), constant(0)), true);
        for i in 0..population {
            facts = facts.assume_condition_field(
                root_condition::int64_signed_less_equal(
                    int64_var(Variable(97_000 + i)),
                    constant(100),
                ),
                true,
            );
        }
        let (answers, work) = crate::instrumentation::measure_deterministic_work(|| {
            [
                facts.decide_boolean_operand(
                    StoredConditionTerm::int64_signed_add_overflows(&x, &zero).producer_view(),
                ),
                facts.decide_boolean_operand(
                    StoredConditionTerm::int64_signed_add_overflows(&zero, &x).producer_view(),
                ),
                facts.decide_boolean_operand(
                    StoredConditionTerm::int64_signed_subtract_overflows(&x, &zero).producer_view(),
                ),
                facts.decide_boolean_operand(
                    root_condition::int64_equal(
                        binary_root!(Int64, Add, x.clone(), zero.clone()),
                        x.clone(),
                    )
                    .producer_view(),
                ),
                facts.decide_boolean_operand(
                    root_condition::int64_equal(
                        binary_root!(Int64, Subtract, x.clone(), zero.clone()),
                        x.clone(),
                    )
                    .producer_view(),
                ),
            ]
        });
        assert_eq!(
            answers,
            [
                Some(false),
                Some(false),
                Some(false),
                Some(true),
                Some(true)
            ]
        );
        assert!(work > 0);
        assert_eq!(
            facts.decide_boolean_operand(
                root_condition::int64_equal(
                    binary_root!(Int64, Add, x.clone(), constant(1)),
                    x.clone()
                )
                .producer_view()
            ),
            None
        );
        if let Some(baseline) = baseline_work {
            assert!(work <= baseline + 4, "work {work}, baseline {baseline}");
        } else {
            baseline_work = Some(work);
        }
        // An unknown nonzero addend/subtrahend can still overflow.
        assert_eq!(
            facts.decide_boolean_operand(
                StoredConditionTerm::int64_signed_add_overflows(&x, &constant(1)).producer_view()
            ),
            None
        );
        assert_eq!(
            facts.decide_boolean_operand(
                StoredConditionTerm::int64_signed_subtract_overflows(&x, &constant(1))
                    .producer_view()
            ),
            None
        );
        assert_eq!(
            facts.decide_boolean_operand(
                StoredConditionTerm::int64_signed_subtract_overflows(&zero, &x).producer_view()
            ),
            None
        );
    }
    for edge in [i64::MIN, i64::MAX] {
        let facts = PureFactContext::new()
            .assume_condition_field(root_condition::int64_equal(zero.clone(), constant(0)), true);
        assert_eq!(
            facts.decide_boolean_operand(
                StoredConditionTerm::int64_signed_add_overflows(&constant(edge), &zero)
                    .producer_view()
            ),
            Some(false)
        );
        assert_eq!(
            facts.decide_boolean_operand(
                StoredConditionTerm::int64_signed_subtract_overflows(&constant(edge), &zero)
                    .producer_view()
            ),
            Some(false)
        );
    }
}

#[test]
fn int64_zero_identity_chains_scale_with_the_queried_term() {
    let x = int64_var(Variable(98_001));
    let zero = int64_var(Variable(98_002));
    let facts = PureFactContext::new().assume_condition_field(
        root_condition::int64_equal(zero.clone(), int64_literal(0)),
        true,
    );
    let mut previous = None;
    for depth in [8usize, 32, 128, 512] {
        let mut term = x.clone();
        for _ in 0..depth {
            term = binary_root!(Int64, Add, term, zero.clone());
        }
        let query = root_condition::int64_equal(term, x.clone());
        let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.decide_boolean_operand(query.producer_view())
        });
        assert_eq!(answer, Some(true));
        assert!(work > 0);
        if let Some((old_depth, old_work)) = previous {
            assert!(
                work <= old_work * depth / old_depth + 32,
                "{depth}: {work}, previous {old_work}"
            );
        }
        previous = Some((depth, work));
    }
}

#[test]
fn bit_preserving_64_bit_conversion_equalities_are_indexed_and_scale() {
    let value = int64_var(Variable(99_001));
    let unsigned_value = uint64_var(Variable(99_001));
    let mut baseline = None;
    for population in [8u64, 32, 128] {
        let mut facts = PureFactContext::new();
        for index in 0..population {
            facts = facts.assume_condition_field(
                root_condition::uint64_equal(
                    uint64_var(Variable(100_000 + index)),
                    uint64_literal(0),
                ),
                true,
            );
        }
        let query = root_condition::uint64_equal(
            legacy_cast(MachineCastSpelling::UInt64FromInt64, value.clone()),
            unsigned_value.clone(),
        );
        let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.decide_boolean_operand(query.producer_view())
        });
        assert_eq!(answer, Some(true));
        if let Some(previous) = baseline {
            assert!(work <= previous + 4, "work {work}, baseline {previous}");
        } else {
            baseline = Some(work);
        }
    }
    let facts = PureFactContext::new();
    let mut previous = None;
    for depth in [8usize, 32, 128, 512] {
        let mut term = value.clone();
        for _ in 0..depth {
            term = legacy_cast(MachineCastSpelling::UInt64FromInt64, term);
        }
        let query = root_condition::uint64_equal(term, unsigned_value.clone());
        let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.decide_boolean_operand(query.producer_view())
        });
        assert_eq!(answer, Some(true));
        if let Some((old_depth, old_work)) = previous {
            assert!(
                work <= old_work * depth / old_depth + 32,
                "{depth}: {work}, previous {old_work}"
            );
        }
        previous = Some((depth, work));
    }
}

#[test]
fn signed_wide_interval_queries_ignore_bound_bucket_size() {
    let mut baseline = None;
    for size in [4, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int64_var(Variable(982002));
        let mut facts = PureFactContext::new();
        for offset in 0..size {
            facts = facts.assume_condition_field(
                root_condition::int64_signed_less_equal(int64_literal(-1000 - offset), x.clone()),
                true,
            );
            facts = facts.assume_condition_field(
                root_condition::int64_signed_less_equal(x.clone(), int64_literal(1000 + offset)),
                true,
            );
        }
        let (range, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.int64_interval_view(view(&x))
        });
        assert_eq!(range, Some((-1000, 1000)));
        if let Some(expected) = baseline {
            assert_eq!(work, expected, "size={size}");
        } else {
            baseline = Some(work);
        }
    }
}

#[test]
fn shared_masked_order_queries_do_not_export_growing_operands() {
    use crate::kernel::{IntegerTerm, KernelTerm, KernelType, SharedMachineIntegerTerm};
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(985302));
        let mask = int32_literal(127);
        let context = PureFactContext::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                );
                let masked = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::BitwiseAnd,
                    [root.clone(), mask.clone()],
                );
                let machine = SharedMachineIntegerTerm::from_shared(ty, masked).unwrap();
                for (bound, expected) in [(128, Some(true)), (0, Some(false)), (42, None)] {
                    let query = crate::kernel::IntegerComparisonOperator::LessThan.written(
                        IntegerTerm::Machine(machine.clone()).into(),
                        IntegerTerm::constant(bound.into()).into(),
                    );
                    assert_eq!(context.decide_masked_order(query.producer_view()), expected);
                    if expected.is_some() {
                        assert_eq!(
                            context.decide_boolean_operand(query.producer_view()),
                            expected
                        );
                    }
                    assert!(!machine.has_boxed_operand());
                }
            }
        });
        samples.push((size, work));
    }
    for [(small, sw), (large, lw)] in samples.array_windows() {
        assert!(lw * small * 4 <= sw * large * 5, "{samples:?}");
    }
}

#[test]
fn shared_widened_queries_and_evidence_do_not_export_operands() {
    use crate::kernel::{
        IntegerTerm, KernelTerm, KernelType, MachineCastSpelling as E, SharedMachineIntegerTerm,
    };
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::UInt32.program_type()),
            Variable(986201),
        );
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        let operand =
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt32, root.clone())
                .unwrap();
        let widened = KernelTerm::machine_cast_shared(
            E::Int64FromUInt32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            root,
        );
        let sum = SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::Int64,
            KernelTerm::machine_binary_shared(
                MachineIntegerType::Int64,
                MachineBinaryOp::Add,
                [widened.clone(), widened],
            ),
        )
        .unwrap();
        // Isolate comparison/evidence queries from ordinary fact admission,
        // whose native-comparison compatibility bridge is not yet migrated.
        let context = PureFactContext::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (bound, expected) in [
                (2 * i64::from(u32::MAX), Some(true)),
                (2 * i64::from(u32::MAX) - 1, None),
                (-1, Some(false)),
            ] {
                let condition = crate::kernel::IntegerComparisonOperator::LessEqual.written(
                    IntegerTerm::Machine(sum.clone()).into(),
                    IntegerTerm::constant(bound.into()).into(),
                );
                assert_eq!(
                    context.decide_widened_sum_bound(condition.producer_view()),
                    expected
                );
                if expected.is_some() {
                    assert_eq!(
                        context.decide_boolean_operand(condition.producer_view()),
                        expected
                    );
                }
                let sources = context
                    .widened_unsigned_sum_bound_premises(condition.producer_view())
                    .unwrap();
                assert!(sources.is_empty());
                if expected == Some(true) {
                    let (evidence, _) = context
                        .selected_for_test()
                        .proves_atomic_for_derivation_with_id(
                            &Proposition::condition_is(condition, true),
                            true,
                        );
                    assert!(matches!(evidence, Some(crate::kernel::AtomicPropositionDerivationEvidence::WidenedUnsignedSumBound)));
                }
                assert!(!sum.has_boxed_operand());
                assert!(!operand.has_boxed_operand());
            }
        });
        samples.push((size, work));
    }
    for [(small, sw), (large, lw)] in samples.array_windows() {
        assert!(lw * small * 4 <= sw * large * 5, "{samples:?}");
    }
}

#[test]
fn widened_source_selection_is_bounded_in_related_bounds() {
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let value = uint32_var(Variable(986202));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(
                root_condition::unsigned_less_equal(
                    value.clone(),
                    uint32_literal(100 + index as u32),
                ),
                true,
            );
        }
        let sum = binary_root!(
            Int64,
            Add,
            legacy_cast(MachineCastSpelling::Int64FromUInt32, value.clone()),
            legacy_cast(MachineCastSpelling::Int64FromUInt32, value),
        );
        let query = root_condition::int64_signed_less_equal(sum, int64_literal(200));
        let (sources, work) = crate::instrumentation::measure_deterministic_work(|| {
            context
                .widened_unsigned_sum_bound_premises(query.producer_view())
                .unwrap()
        });
        assert!(sources.len() <= 12);
        let selected = sources
            .into_iter()
            .fold(PureFactContext::new(), |context, source| {
                context.assume_proposition(source)
            });
        assert_eq!(
            selected.decide_widened_sum_bound(query.producer_view()),
            Some(true)
        );
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn indexed_lower_bound_decision_retains_shared_operands() {
    use crate::kernel::{
        IntegerTerm, KernelTerm, KernelType, MachineBinaryOp, SharedMachineIntegerTerm,
    };
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(986302),
        );
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        let operand =
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap();
        let observed = IntegerTerm::Machine(operand.clone());
        let lower = crate::kernel::IntegerComparisonOperator::LessEqual.written(
            IntegerTerm::constant(3.into()).into(),
            observed.clone().into(),
        );
        let upper = crate::kernel::IntegerComparisonOperator::LessEqual.written(
            observed.clone().into(),
            IntegerTerm::constant(7.into()).into(),
        );
        // Exercise the migrated index and dispatcher independently of the
        // full admission bridge, which still files a boxed compatibility fact.
        let mut facts = PureFactContext::new();
        facts.checked_order_bounds.adjust(&lower, true);
        facts.checked_order_bounds.adjust(&upper, true);
        for (value, expected) in [(2, Some(true)), (5, None), (8, Some(false))] {
            let query = crate::kernel::IntegerComparisonOperator::GreaterEqual.written(
                observed.clone().into(),
                IntegerTerm::constant(value.into()).into(),
            );
            assert_eq!(
                facts.decide_indexed_greater_equal(query.producer_view()),
                expected
            );
            if expected.is_some() {
                assert_eq!(
                    facts.decide_boolean_operand(query.producer_view()),
                    expected
                );
            }
            assert!(!operand.has_boxed_operand());
        }
    }
}

#[test]
fn signed_ranges_keep_shared_prefixes_and_memoize_refusals() {
    use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, SharedMachineIntegerTerm};
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        for ambient in [1, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = MachineIntegerType::Int32;
            let x = int32_var(Variable(994601));
            let mut facts = PureFactContext::new()
                .assume_condition_field(
                    root_condition::signed_less_equal(int32_literal(0), x.clone()),
                    true,
                )
                .assume_condition_field(
                    root_condition::signed_less_equal(x.clone(), int32_literal(1)),
                    true,
                );
            for i in 0..ambient {
                facts = facts.assume_condition_field(
                    root_condition::int32_equal(int32_var(Variable(995600 + i)), int32_literal(3)),
                    true,
                );
            }
            let mut root =
                KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(994601));
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                for level in 1..=size {
                    root = KernelTerm::machine_binary_shared(
                        ty,
                        MachineBinaryOp::Add,
                        [root.clone(), root.clone()],
                    );
                    let operand = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
                    let expected = if level < 31 {
                        Some((0, 1i64 << level))
                    } else {
                        None
                    };
                    assert_eq!(facts.signed_interval_view(operand.operand_view()), expected);
                    assert!(!operand.has_boxed_operand());
                }
            });
            samples.push((size, ambient, work));
        }
    }
    for pair in samples.as_chunks::<2>().0 {
        assert!(pair[1].2 <= pair[0].2 * 2 + 64, "{samples:?}");
    }
    for pair in samples.as_chunks::<2>().0.windows(2) {
        let (small, _, sw) = pair[0][0];
        let (large, _, lw) = pair[1][0];
        assert!(
            lw * small as usize <= sw * large as usize * 2,
            "{samples:?}"
        );
    }
}

#[test]
fn shared_overflow_queries_keep_prefixes_across_context_changes() {
    use crate::kernel::machine_integer::{Operation, definedness};
    use crate::kernel::{KernelTerm, KernelType, SharedMachineIntegerTerm};
    let mut samples = Vec::new();
    // Cross the 32-bit wrap threshold while keeping admission in the fast gate.
    for size in [4, 12, 36] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(996701));
        let mut context = PureFactContext::new();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                );
                let operand = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                let observed = IntegerTerm::Machine(operand.clone());
                let exact = Operation::Add.exact(observed.clone(), IntegerTerm::constant(2.into()));
                let query = definedness::overflow_query_of_integer_bound(
                    &definedness::ordinary_bounds(format, exact)[0],
                    std::iter::once(format),
                )
                .unwrap();
                // File the bounds normally, so their context identity and
                // interval memoization are the ones used during proof steps.
                context = context
                    .assume_condition_field(
                        crate::kernel::IntegerComparisonOperator::LessEqual.written(
                            IntegerTerm::constant(0.into()).into(),
                            observed.clone().into(),
                        ),
                        true,
                    )
                    .assume_condition_field(
                        crate::kernel::IntegerComparisonOperator::LessEqual
                            .written(observed.into(), IntegerTerm::constant(10.into()).into()),
                        true,
                    );
                assert_eq!(
                    context.decide_overflow_query(&query),
                    Some(false),
                    "prefix {index}"
                );
                context = context.clone().assume_condition_field(
                    root_condition::int32_equal(
                        int32_var(Variable(996800 + index)),
                        int32_literal(3),
                    ),
                    true,
                );
                assert_eq!(context.decide_overflow_query(&query), Some(false));
                assert!(!operand.has_boxed_operand());
            }
        });
        samples.push((size as usize, work));
    }
    for [(small, sw), (large, lw)] in samples.array_windows() {
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn retained_overflow_source_lookup_ignores_unrelated_guards() {
    use crate::kernel::SharedMachineIntegerTerm;
    use crate::kernel::machine_integer::{Operation, definedness};
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let written = int32_var(Variable(997701));
        let operand = SharedMachineIntegerTerm::from_shared(format, written.clone()).unwrap();
        let source = Proposition::condition_is(
            StoredConditionTerm::written_overflow(
                format,
                OverflowOperation::Multiply,
                [view(&written), view(&int32_literal(2))],
            ),
            false,
        );
        let mut context = PureFactContext::new().assume_proposition(source.clone());
        for i in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::written_overflow(
                    format,
                    OverflowOperation::Multiply,
                    [
                        view(&int32_var(Variable(997800 + i))),
                        view(&int32_literal(2)),
                    ],
                ),
                false,
            );
        }
        let exact = Operation::Multiply.exact(
            IntegerTerm::Machine(operand.clone()),
            IntegerTerm::constant(2.into()),
        );
        let query = definedness::overflow_query_of_integer_bound(
            &definedness::ordinary_bounds(format, exact)[0],
            std::iter::once(format),
        )
        .unwrap();
        let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.contains_known_overflow_query(&query, false)
        });
        assert!(answer);
        assert_eq!(context.stated_overflow_source(&query, false), Some(&source));
        assert!(!operand.has_boxed_operand());
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

/// `n <= n + m` reads the recorded bound of `n` and of `m`. Neither unrelated
/// bounds nor more bounds on the two lengths are visited.
#[test]
fn a_summand_below_its_sum_reads_only_the_two_recorded_bounds() {
    let le = root_condition::uint64_less_equal;
    let measure = |unrelated: u64, related: u64, bounded: bool| {
        let n = uint64_var(Variable(510_001));
        let m = uint64_var(Variable(510_002));
        let mut facts = PureFactContext::new();
        for index in 0..unrelated {
            let other = uint64_var(Variable(520_000 + index));
            facts = facts.assume_condition_field(le(other, uint64_literal(1000 + index)), true);
        }
        for index in 0..=related {
            let bound = || uint64_literal((1 << 62) + index);
            facts = facts.assume_condition_field(le(n.clone(), bound()), true);
            if bounded {
                facts = facts.assume_condition_field(le(m.clone(), bound()), true);
            }
        }
        let query = le(n.clone(), binary_root!(UInt64, Add, n.clone(), m.clone()));
        let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.decide_summand_at_most_unsigned_sum(query.producer_view())
        });
        assert_eq!(answer, bounded);
        work
    };
    for bounded in [true, false] {
        let base = measure(8, 0, bounded);
        for (unrelated, related) in [(32, 0), (128, 0), (8, 8), (8, 32), (8, 128)] {
            assert_eq!(measure(unrelated, related, bounded), base);
        }
    }
}
