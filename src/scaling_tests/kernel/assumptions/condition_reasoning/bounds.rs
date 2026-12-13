use super::*;
use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, Variable};

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn shared_bound_consumers_preserve_dag_operands() {
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        for ambient in [0, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = MachineIntegerType::Int32;
            let mut facts = PureFactContext::new();
            for i in 0..ambient {
                facts = facts.assume_condition_field(
                    StoredConditionTerm::int32_equal(
                        OldMachineTerm::var(Variable(995000 + i)),
                        OldMachineTerm::constant(7),
                    ),
                    true,
                );
            }
            let mut root =
                KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(994201));
            let observe = |term| IntegerTerm::from_machine(ty, term).unwrap();
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                for level in 0..size {
                    let x = OldMachineTerm::var(Variable(996000 + level * 2));
                    let y = OldMachineTerm::var(Variable(996001 + level * 2));
                    root = KernelTerm::machine_binary_shared(
                        ty,
                        MachineBinaryOp::Add,
                        [root.clone(), root.clone()],
                    );
                    let operand = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
                    let first = crate::kernel::IntegerComparisonOperator::LessEqual
                        .condition(observe(x.clone()), IntegerTerm::Machine(operand.clone()));
                    let second = crate::kernel::IntegerComparisonOperator::LessEqual
                        .condition(IntegerTerm::Machine(operand.clone()), observe(y.clone()));
                    facts = facts
                        .assume_condition_field(first, true)
                        .assume_condition_field(second, true);
                    assert!(facts.has_upper_bound_at_or_below_views(V::Old(&x), V::Old(&y)));
                    assert!(shared_signed_const_add(operand.operand_view(), 1).is_none());
                    assert!(!shared_successor_of(operand.operand_view(), V::Old(&y)));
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
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn shared_comparison_class_queries_do_not_export_dag_prefixes() {
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        // Both samples have order classes: an entirely empty graph can skip
        // registration by kind, which is a different path from a keyed miss.
        for ambient in [1, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = MachineIntegerType::Int32;
            let mut facts = PureFactContext::new();
            for i in 0..ambient {
                facts = facts.assume_condition_field(
                    StoredConditionTerm::signed_less_equal(
                        OldMachineTerm::var(Variable(997000 + i)),
                        OldMachineTerm::constant(7),
                    ),
                    true,
                );
            }
            let mut root =
                KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(994401));
            let right = OldMachineTerm::var(Variable(994402));
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                for level in 0..size {
                    root = KernelTerm::machine_binary_shared(
                        ty,
                        MachineBinaryOp::Add,
                        [root.clone(), root.clone()],
                    );
                    let operand = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
                    let query = crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                        IntegerTerm::Machine(operand.clone()),
                        IntegerTerm::from_machine(ty, right.clone()).unwrap(),
                    );
                    let (op, operands) =
                        crate::kernel::machine_integer::comparison::written_integer_comparison(
                            query.producer_view(),
                        )
                        .unwrap();
                    assert!(!facts.equality_graph.knows_integer_comparison(
                        op,
                        operands.each_ref(),
                        true
                    ));
                    assert!(!facts.equality_graph.knows_integer_comparison(
                        op,
                        operands.each_ref(),
                        false
                    ));
                    assert!(!operand.has_boxed_operand());
                    let alias = OldMachineTerm::var(Variable(998000 + level));
                    let child = facts
                        .clone()
                        .assume_condition_field(
                            crate::kernel::IntegerComparisonOperator::Equal.condition(
                                IntegerTerm::Machine(operand.clone()),
                                IntegerTerm::from_machine(ty, alias.clone()).unwrap(),
                            ),
                            true,
                        )
                        .assume_condition_field(
                            StoredConditionTerm::signed_less_equal(alias, right.clone()),
                            true,
                        );
                    // This is the full dispatcher, through an equality alias
                    // rather than an exact observation-index hit.
                    assert_eq!(
                        child.decide_boolean_operand(query.producer_view()),
                        Some(true)
                    );
                    assert!(!operand.has_boxed_operand());
                    assert!(!facts.equality_graph.knows_integer_comparison(
                        op,
                        operands.each_ref(),
                        true
                    ));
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
fn shared_exact_order_walk_visits_dag_endpoints_once() {
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        for ambient in [0, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = MachineIntegerType::Int32;
            let variable =
                KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(997001));
            let first = SharedMachineIntegerTerm::from_shared(
                ty,
                KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [variable.clone(), variable],
                ),
            )
            .unwrap();
            let mut last = first.clone();
            let mut roots = vec![first.clone()];
            let mut facts = PureFactContext::new();
            for i in 0..ambient {
                facts = facts.assume_condition_field(
                    StoredConditionTerm::signed_less_than(
                        OldMachineTerm::var(Variable(998000 + i * 2)),
                        OldMachineTerm::var(Variable(998001 + i * 2)),
                    ),
                    true,
                );
            }
            for _ in 0..size {
                let V::Shared(root) = last.operand_view() else {
                    panic!("shared root")
                };
                let next = SharedMachineIntegerTerm::from_shared(
                    ty,
                    KernelTerm::machine_binary_shared(
                        ty,
                        MachineBinaryOp::Add,
                        [root.clone(), root.clone()],
                    ),
                )
                .unwrap();
                facts = facts.assume_condition_field(
                    crate::kernel::IntegerComparisonOperator::LessThan.condition(
                        IntegerTerm::Machine(last),
                        IntegerTerm::Machine(next.clone()),
                    ),
                    true,
                );
                roots.push(next.clone());
                last = next;
            }
            assert!(
                roots.iter().all(|root| !root.has_boxed_operand()),
                "admission exported an endpoint"
            );
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(facts.has_exact_order_path_views(
                    first.operand_view(),
                    last.operand_view(),
                    true
                ));
                let missing =
                    KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(997002));
                assert!(!facts.has_exact_order_path_views(
                    first.operand_view(),
                    V::Shared(&missing),
                    true
                ));
            });
            assert!(roots.iter().all(|root| !root.has_boxed_operand()));
            samples.push((size, ambient, work));
        }
    }
    for pair in samples.as_chunks::<2>().0 {
        assert_eq!(pair[0].2, pair[1].2, "{samples:?}");
    }
    for pair in samples.as_chunks::<2>().0.windows(2) {
        let (small, _, sw) = pair[0][0];
        let (large, _, lw) = pair[1][0];
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn initialized_range_order_collection_does_not_enumerate_elements() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut costs = Vec::new();
    for size in [16, 1024, 1_000_000] {
        let var = Variable(9_200_100);
        let index = OldMachineTerm::var(var);
        let guard = Proposition::And(
            Box::new(Proposition::condition_is(
                StoredConditionTerm::signed_less_equal(0u32.into(), index.clone()),
                true,
            )),
            Box::new(Proposition::condition_is(
                StoredConditionTerm::signed_less_than(
                    index.clone(),
                    OldMachineTerm::constant(size),
                ),
                true,
            )),
        );
        let source = crate::kernel::quantifiers::test_forall(
            Default::default(),
            var,
            Sort::ProgramInt32,
            Proposition::Implies(
                Box::new(guard),
                Box::new(Proposition::MemoryReadDefined {
                    point: Default::default(),
                    at: None,
                    memory: SymbolicMemory::new(),
                    pointer: Address::symbolic(Variable(9_200_101))
                        .offset_by_elements(crate::kernel::MachineOperandView::Old(&index), 4),
                    value_type: ProgramType::Int32,
                }),
            ),
        );
        let context = PureFactContext::new();
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            let mut facts = Vec::new();
            context.collect_finite_forall_order_facts(&source, &mut facts);
            assert!(facts.is_empty());
            assert!(
                !context.proposition_proves_condition(
                    &source,
                    StoredConditionTerm::signed_less_than(OldMachineTerm::var(var), 7u32.into())
                        .producer_view(),
                    true,
                )
            );
        });
        costs.push(cost);
    }
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

/// A constant's bucket in the order-bounds index holds every bound against
/// that constant anywhere in the program (each loop's `i <= 4`). An order
/// decision against the constant reads the other operand's bounds and never
/// that bucket, so its work is the same as unrelated `x <= 4` bounds grow,
/// for a hit (`left <= 2` proves `left < 4`) and a miss alike.
#[test]
fn order_decisions_against_a_constant_ignore_its_other_bounds() {
    use crate::kernel::CompareRelation;
    let mut samples = Vec::new();
    for ambient in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let four = OldMachineTerm::constant(4);
        let left = OldMachineTerm::var(Variable(993001));
        let other = OldMachineTerm::var(Variable(993002));
        let mut facts = PureFactContext::new();
        for i in 0..ambient {
            facts = facts.assume_condition_field(
                StoredConditionTerm::signed_less_equal(
                    OldMachineTerm::var(Variable(993100 + i)),
                    four.clone(),
                ),
                true,
            );
        }
        facts = facts.assume_condition_field(
            StoredConditionTerm::signed_less_equal(left.clone(), OldMachineTerm::constant(2)),
            true,
        );
        let (decisions, work) = crate::instrumentation::measure_deterministic_work(|| {
            [
                facts.decide_signed_order_views(
                    CompareRelation::LessThan,
                    V::Old(&left),
                    V::Old(&four),
                ),
                facts.decide_signed_order_views(
                    CompareRelation::GreaterThan,
                    V::Old(&four),
                    V::Old(&left),
                ),
                facts.decide_signed_order_views(
                    CompareRelation::LessThan,
                    V::Old(&other),
                    V::Old(&four),
                ),
                facts.decide_signed_order_views(
                    CompareRelation::GreaterThan,
                    V::Old(&four),
                    V::Old(&other),
                ),
            ]
        });
        assert_eq!(decisions, [Some(true), Some(true), None, None]);
        samples.push((ambient, work));
    }
    println!("constant-bucket order decisions: {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work == samples[0].1),
        "order decisions against a constant grow with its unrelated bounds: {samples:?}"
    );
}
