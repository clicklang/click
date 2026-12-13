// Scaling tests of `src/kernel/assumptions/condition_reasoning/order_paths.rs` (module `slice_index_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn wide_order_chain_work_follows_the_chain_and_not_unrelated_facts() {
    let v = |n: u64| OldMachineTerm::var(Variable(996000 + n));
    let lt = StoredConditionTerm::uint64_less_than;
    let u = OldMachineTerm::uint64_constant;
    // A chain of fixed length beside a growing set of unrelated facts,
    // some sharing a literal endpoint with the question.
    let mut beside = Vec::new();
    for size in [2, 4, 8, 16] {
        let mut facts = PureFactContext::new();
        for i in 0..4 {
            facts = facts.assume_condition_field(lt(v(i), v(i + 1)), true);
        }
        facts = facts.assume_condition_field(lt(v(4), u(1000)), true);
        for i in 0..size {
            facts = facts
                .assume_condition_field(lt(v(10_000 + i), v(20_000 + i)), true)
                .assume_condition_field(lt(u(0), v(30_000 + i)), true)
                .assume_condition_field(lt(v(40_000 + i), u(1000)), true);
        }
        let (answers, work) = crate::instrumentation::measure_deterministic_work(|| {
            [
                facts.decide_boolean_operand(lt(v(0), v(4)).producer_view()),
                facts.decide_boolean_operand(lt(v(0), u(1000)).producer_view()),
                facts.decide_boolean_operand(lt(v(4), v(0)).producer_view()),
            ]
        });
        assert_eq!(answers, [Some(true), Some(true), Some(false)]);
        beside.push(work);
    }
    assert!(beside.iter().all(|work| *work == beside[0]), "{beside:?}");
    // A growing chain costs work linear in its length. The difference
    // graph answers a chain of at most `EDGE_LIMIT` edges; a longer one is
    // left to the order walk, which costs more per edge. Each regime is
    // checked on its own sizes, so the step between them is not read as
    // growth.
    let limit = crate::kernel::difference_graph::EDGE_LIMIT as u64;
    for sizes in [
        [limit / 4, limit / 2, limit].as_slice(),
        &[2 * limit, 4 * limit, 8 * limit, 16 * limit],
    ] {
        let mut along = Vec::new();
        for &size in sizes {
            let mut facts = PureFactContext::new();
            for i in 0..size {
                facts = facts.assume_condition_field(lt(v(i), v(i + 1)), true);
            }
            let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.decide_boolean_operand(lt(v(0), v(size)).producer_view())
            });
            assert_eq!(answer, Some(true));
            along.push((size, work));
        }
        for pair in along.windows(2) {
            assert!(pair[1].1 <= 3 * pair[0].1, "{along:?}");
        }
    }
}

#[test]
fn uint64_constant_order_strengthening_is_sound_at_full_width_and_scales() {
    let n = OldMachineTerm::var(Variable(998001));
    let c = OldMachineTerm::uint64_constant;
    let mut work_counts = Vec::new();
    for size in [8, 32, 128] {
        let mut facts = PureFactContext::new();
        for i in 0..size {
            // Shared endpoints exercise the dangerous constant-index shape.
            facts = facts.assume_condition_field(
                StoredConditionTerm::uint64_less_than(
                    c(0),
                    OldMachineTerm::var(Variable(999000 + i)),
                ),
                true,
            );
        }
        facts = facts.assume_condition_field(
            StoredConditionTerm::uint64_greater_than(n.clone(), c(4294967295)),
            true,
        );
        let (answers, work) = crate::instrumentation::measure_deterministic_work(|| {
            [
                facts.decide_boolean_operand(
                    StoredConditionTerm::uint64_less_than(n.clone(), c(253)).producer_view(),
                ),
                facts.decide_boolean_operand(
                    StoredConditionTerm::uint64_less_equal(n.clone(), c(65535)).producer_view(),
                ),
                facts.decide_boolean_operand(
                    StoredConditionTerm::uint64_less_than(c(0), n.clone()).producer_view(),
                ),
                facts.decide_boolean_operand(
                    StoredConditionTerm::uint64_equal(n.clone(), c(0)).producer_view(),
                ),
            ]
        });
        assert_eq!(answers, [Some(false), Some(false), Some(true), Some(false)]);
        work_counts.push(work);
    }
    assert!(work_counts[0] > 0);
    assert!(
        work_counts.iter().all(|work| *work == work_counts[0]),
        "{work_counts:?}"
    );
    for bound in [
        0,
        253,
        65535,
        4294967295,
        i64::MAX as u64,
        i64::MAX as u64 + 1,
        u64::MAX,
    ] {
        let facts = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::uint64_less_equal(n.clone(), c(bound)),
            true,
        );
        assert_eq!(
            facts.decide_boolean_operand(
                StoredConditionTerm::uint64_greater_than(n.clone(), c(bound)).producer_view()
            ),
            Some(false)
        );
        if bound < u64::MAX {
            assert_eq!(
                facts.decide_boolean_operand(
                    StoredConditionTerm::uint64_less_than(n.clone(), c(bound + 1)).producer_view()
                ),
                Some(true)
            );
            assert_eq!(
                facts.decide_boolean_operand(
                    StoredConditionTerm::uint64_equal(n.clone(), c(bound + 1)).producer_view()
                ),
                Some(false)
            );
        }
        assert_ne!(
            facts.decide_boolean_operand(
                StoredConditionTerm::uint64_less_than(n.clone(), c(bound)).producer_view()
            ),
            Some(true)
        );
    }
    let negative = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::uint64_less_equal(n.clone(), c(65535)),
        false,
    );
    assert_eq!(
        negative.decide_boolean_operand(
            StoredConditionTerm::uint64_less_than(n.clone(), c(253)).producer_view()
        ),
        Some(false)
    );
    assert_eq!(
        PureFactContext::new().decide_boolean_operand(
            StoredConditionTerm::uint64_less_than(n, c(253)).producer_view()
        ),
        None
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn uint64_slice_remainder_bounds_ignore_unrelated_facts() {
    let length = OldMachineTerm::var(Variable(993001));
    let midpoint = OldMachineTerm::var(Variable(993002));
    let difference = OldMachineTerm::uint64_subtract(length.clone(), midpoint.clone());
    let positive = StoredConditionTerm::uint64_less_than(
        OldMachineTerm::uint64_constant(0),
        difference.clone(),
    );
    let bounded = StoredConditionTerm::uint64_less_equal(difference, length.clone());
    let mut work = Vec::new();
    for size in [1, 4, 16, 64] {
        let mut context = PureFactContext::new();
        for n in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::uint64_less_equal(
                    OldMachineTerm::var(Variable(994000 + n)),
                    OldMachineTerm::uint64_constant(100),
                ),
                true,
            );
        }
        context = context.assume_condition_field(
            StoredConditionTerm::uint64_less_than(midpoint.clone(), length.clone()),
            true,
        );
        let (_, used) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                context.selected_for_test().decide_selected_field(&positive),
                Some(true)
            );
            assert_eq!(
                context.selected_for_test().decide_selected_field(&bounded),
                Some(true)
            );
        });
        work.push(used);
    }
    // Unrelated facts must not increase work; cheaper lookups are allowed.
    assert!(work.iter().all(|used| *used <= work[0]), "{work:?}");
    let unbounded = PureFactContext::new();
    assert_ne!(
        unbounded
            .selected_for_test()
            .decide_selected_field(&positive),
        Some(true)
    );
    assert_ne!(
        unbounded
            .selected_for_test()
            .decide_selected_field(&bounded),
        Some(true)
    );
    let underflow = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::uint64_greater_than(midpoint, length),
        true,
    );
    assert_ne!(
        underflow
            .selected_for_test()
            .decide_selected_field(&bounded),
        Some(true)
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn uint64_slice_index_transport_is_sound_and_ignores_unrelated_bounds() {
    let index = OldMachineTerm::var(Variable(991001));
    let length = OldMachineTerm::var(Variable(991002));
    let index_word = OldMachineTerm::uint32_from_64(index.clone());
    let length_word = OldMachineTerm::uint32_from_64(length.clone());
    let goal = StoredConditionTerm::signed_less_than(index_word.clone(), length_word);
    let mut work = Vec::new();
    for size in [8, 32, 128] {
        let mut context = PureFactContext::new();
        for n in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::uint64_less_equal(
                    OldMachineTerm::var(Variable(992000 + n)),
                    OldMachineTerm::uint64_constant(100),
                ),
                true,
            );
        }
        context = context
            .assume_condition_field(
                StoredConditionTerm::uint64_less_than(index.clone(), length.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::uint64_less_equal(
                    length.clone(),
                    OldMachineTerm::uint64_constant(i32::MAX as u64),
                ),
                true,
            );
        let (_, used) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                context.decide_small_uint64_index_order(goal.producer_view()),
                Some(true)
            );
            assert_eq!(
                context.decide_small_uint64_index_order(
                    StoredConditionTerm::signed_less_equal(
                        OldMachineTerm::constant(0),
                        index_word.clone()
                    )
                    .producer_view()
                ),
                Some(true)
            );
        });
        work.push(used);
    }
    // Unrelated bounds must not increase work; cheaper lookups are allowed.
    assert!(work.iter().all(|used| *used <= work[0]), "{work:?}");
    let unbounded = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::uint64_less_than(index.clone(), length.clone()),
        true,
    );
    assert_eq!(
        unbounded.decide_small_uint64_index_order(goal.producer_view()),
        None
    );
    let high = unbounded.assume_condition_field(
        StoredConditionTerm::uint64_less_equal(length, OldMachineTerm::uint64_constant(4294967296)),
        true,
    );
    assert_eq!(
        high.decide_small_uint64_index_order(goal.producer_view()),
        None
    );
    let reversed = PureFactContext::new()
        .assume_condition_field(
            StoredConditionTerm::uint64_less_equal(
                index.clone(),
                OldMachineTerm::uint64_constant(10),
            ),
            true,
        )
        .assume_condition_field(
            StoredConditionTerm::uint64_less_equal(
                OldMachineTerm::var(Variable(991002)),
                OldMachineTerm::uint64_constant(10),
            ),
            true,
        )
        .assume_condition_field(
            StoredConditionTerm::uint64_greater_equal(index, OldMachineTerm::var(Variable(991002))),
            true,
        );
    assert_eq!(
        reversed.decide_small_uint64_index_order(goal.producer_view()),
        Some(false)
    );
}

#[test]
fn shared_wide_order_walks_scale_with_selected_chain() {
    use crate::kernel::{KernelTerm, KernelType, SharedMachineIntegerTerm};
    let mut samples = Vec::new();
    for size in [8, 24, 72] {
        for unrelated in [0, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = MachineIntegerType::UInt64;
            let operand = |id| {
                let root =
                    KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
                SharedMachineIntegerTerm::from_shared(
                    ty,
                    KernelTerm::machine_binary_shared(
                        ty,
                        crate::kernel::MachineBinaryOp::Add,
                        [root.clone(), root],
                    ),
                )
                .unwrap()
            };
            let terms: Vec<_> = (0..=size).map(|i| operand(999100 + i)).collect();
            let observe = |term: &SharedMachineIntegerTerm| IntegerTerm::Machine(term.clone());
            let mut parent = PureFactContext::new();
            for i in 0..unrelated {
                parent = parent.assume_condition_field(
                    crate::kernel::IntegerComparisonOperator::LessThan.condition(
                        observe(&operand(999300 + i)),
                        IntegerTerm::constant(99.into()),
                    ),
                    true,
                );
            }
            let mut context = parent.clone();
            for pair in terms.windows(2) {
                context = context.assume_condition_field(
                    crate::kernel::IntegerComparisonOperator::LessThan
                        .condition(observe(&pair[0]), observe(&pair[1])),
                    true,
                );
            }
            let last = terms.last().unwrap();
            let goal = crate::kernel::IntegerComparisonOperator::LessThan
                .condition(observe(&terms[0]), observe(last));
            let reverse = crate::kernel::IntegerComparisonOperator::LessEqual
                .condition(observe(last), observe(&terms[0]));
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    context.decide_wide_order_chain(goal.producer_view()),
                    Some(true)
                );
                assert_eq!(
                    context.decide_wide_order_chain(reverse.producer_view()),
                    Some(false)
                );
                assert_eq!(parent.decide_wide_order_chain(goal.producer_view()), None);
            });
            assert!(terms.iter().all(|term| !term.has_boxed_operand()));
            samples.push((size as usize, unrelated, work));
        }
    }
    for pair in samples.as_chunks::<2>().0 {
        assert!(pair[1].2 <= pair[0].2 + 32, "{samples:?}");
    }
    for pair in samples.as_chunks::<2>().0.windows(2) {
        let (small, _, sw) = pair[0][0];
        let (large, _, lw) = pair[1][0];
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn signed_order_views_preserve_native_answers_without_exporting() {
    use crate::kernel::{KernelTermExport, KernelTermImport, SharedMachineIntegerTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let x = OldMachineTerm::var(Variable(996701));
    let y = OldMachineTerm::var(Variable(996702));
    let contexts = [
        PureFactContext::new(),
        PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::signed_less_equal(0.into(), x.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::signed_less_equal(x.clone(), 10.into()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::signed_less_than(x.clone(), y.clone()),
                true,
            ),
    ];
    let values = [
        x.clone(),
        y,
        OldMachineTerm::add(x.clone(), 1.into()),
        OldMachineTerm::subtract(x, 1.into()),
        0.into(),
        12.into(),
    ];
    let shared: Vec<_> = values
        .iter()
        .map(|term| {
            SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::Int32,
                KernelTermImport::default()
                    .machine_arithmetic(MachineIntegerType::Int32, term)
                    .unwrap(),
            )
            .unwrap()
        })
        .collect();
    for facts in contexts {
        for (i, left) in values.iter().enumerate() {
            for (j, right) in values.iter().enumerate() {
                for relation in [
                    CompareRelation::LessThan,
                    CompareRelation::LessEqual,
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                ] {
                    let native = facts.decide_signed_order_views(
                        relation,
                        MachineOperandView::Old(left),
                        MachineOperandView::Old(right),
                    );
                    let exports = KernelTermExport::machine_export_count();
                    let retained = facts.decide_signed_order_views(
                        relation,
                        shared[i].operand_view(),
                        shared[j].operand_view(),
                    );
                    assert_eq!(native, retained, "{relation:?}: {left:?}, {right:?}");
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }
}

#[test]
fn signed_order_rules_keep_growing_shared_prefixes() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, SharedMachineIntegerTerm};
    let mut samples = Vec::new();
    for size in [4, 12, 36] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(996711));
        let mut facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                root = KernelTerm::machine_binary_shared(
                    format,
                    crate::kernel::MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                );
                let operand = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                facts = facts.assume_condition_field(
                    StoredConditionTerm::int32_equal(
                        OldMachineTerm::var(Variable(996720 + index)),
                        7.into(),
                    ),
                    true,
                );
                // Each step changes the context. Reflexive and extreme rules
                // must inspect roots without visiting the growing prefix.
                assert_eq!(
                    facts.decide_signed_order_views(
                        CompareRelation::LessThan,
                        operand.operand_view(),
                        operand.operand_view()
                    ),
                    Some(false)
                );
                assert_eq!(
                    facts.decide_signed_order_views(
                        CompareRelation::LessEqual,
                        MachineOperandView::Old(&OldMachineTerm::constant(i32::MIN as u32)),
                        operand.operand_view()
                    ),
                    Some(true)
                );
                assert!(!operand.has_boxed_operand());
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((size as usize, work));
    }
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small * 4 <= sw * large * 5, "{samples:?}");
    }
}

#[test]
fn unsigned_order_views_preserve_native_answers_and_polarity() {
    use crate::kernel::{KernelTermExport, KernelTermImport, SharedMachineIntegerTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let x = OldMachineTerm::var(Variable(996761));
    let y = OldMachineTerm::var(Variable(996762));
    let sum = OldMachineTerm::add_at(MachineIntegerType::UInt32, x.clone(), 1.into());
    let facts = PureFactContext::new()
        .assume_condition_field(
            StoredConditionTerm::unsigned_greater_than(y.clone(), sum.clone()),
            true,
        )
        .assume_condition_field(
            StoredConditionTerm::unsigned_greater_than(x.clone(), y.clone()),
            false,
        );
    let values = [x, sum, y, 0.into(), OldMachineTerm::constant(u32::MAX)];
    let shared: Vec<_> = values
        .iter()
        .map(|term| {
            SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::UInt32,
                KernelTermImport::default()
                    .machine_arithmetic(MachineIntegerType::UInt32, term)
                    .unwrap(),
            )
            .unwrap()
        })
        .collect();
    for (i, left) in values.iter().enumerate() {
        for (j, right) in values.iter().enumerate() {
            for strict in [true, false] {
                let native = facts.decide_unsigned32_order_views(
                    MachineOperandView::Old(left),
                    MachineOperandView::Old(right),
                    strict,
                );
                let exports = KernelTermExport::machine_export_count();
                let retained = facts.decide_unsigned32_order_views(
                    shared[i].operand_view(),
                    shared[j].operand_view(),
                    strict,
                );
                assert_eq!(native, retained, "{left:?}, {right:?}, strict={strict}");
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
}

#[test]
fn shared_successor_transport_uses_ordinary_dispatch_without_export() {
    use crate::kernel::{
        IntegerTerm, KernelTermExport, KernelTermImport, SharedMachineIntegerTerm,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let x = OldMachineTerm::var(Variable(996781));
    let y = OldMachineTerm::var(Variable(996782));
    let facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::signed_less_than(x.clone(), y.clone()),
        true,
    );
    let successor = OldMachineTerm::add(x, 1.into());
    let shared = SharedMachineIntegerTerm::from_shared(
        MachineIntegerType::Int32,
        KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::Int32, &successor)
            .unwrap(),
    )
    .unwrap();
    let query = crate::kernel::IntegerComparisonOperator::LessEqual.condition(
        IntegerTerm::Machine(shared.clone()),
        IntegerTerm::from_machine(
            MachineIntegerType::Int32,
            crate::kernel::MachineOperandView::Old(&y),
        )
        .unwrap(),
    );
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        facts.decide_boolean_operand(query.producer_view()),
        Some(true)
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!shared.has_boxed_operand());
}

#[test]
fn range_membership_retains_shared_order_path_sources() {
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, SharedMachineIntegerTerm,
    };
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(998801));
        let observe = |term: OldMachineTerm| {
            IntegerTerm::from_machine(ty, crate::kernel::MachineOperandView::Old(&term)).unwrap()
        };
        let mut facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for level in 0..size {
                let x = OldMachineTerm::var(Variable(998900 + level * 3));
                let y = OldMachineTerm::var(Variable(998901 + level * 3));
                let missing = OldMachineTerm::var(Variable(998902 + level * 3));
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                );
                let middle = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap(),
                );
                facts = facts.assume_condition_field(
                    StoredConditionTerm::signed_less_equal(0u32.into(), x.clone()),
                    true,
                );
                let parent = facts.clone();
                facts = facts
                    .assume_condition_field(
                        crate::kernel::IntegerComparisonOperator::LessThan
                            .condition(observe(x.clone()), middle.clone()),
                        true,
                    )
                    .assume_condition_field(
                        crate::kernel::IntegerComparisonOperator::LessEqual
                            .condition(middle, observe(y.clone())),
                        true,
                    );
                assert!(
                    crate::kernel::assumptions::bitvector_index_in_range_shallow(
                        &x,
                        &0u32.into(),
                        &y,
                        &facts
                    )
                );
                assert!(
                    !crate::kernel::assumptions::bitvector_index_in_range_shallow(
                        &x,
                        &0u32.into(),
                        &missing,
                        &facts
                    )
                );
                assert!(
                    !crate::kernel::assumptions::bitvector_index_in_range_shallow(
                        &x,
                        &0u32.into(),
                        &y,
                        &parent
                    )
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((size as usize, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 * pair[0].0 <= pair[0].1 * pair[1].0 * 2,
            "{samples:?}"
        );
    }
}
