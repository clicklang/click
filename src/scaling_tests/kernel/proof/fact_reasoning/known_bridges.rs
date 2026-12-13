use super::*;

#[test]
fn exact_float_bounds_check_only_the_input_endpoint() {
    let _session = VerificationSession::enter();
    let ty = KernelType::Program(ProgramType::Float32);
    let input = KernelTerm::variable(ty.clone(), Variable(995728));
    let other = KernelTerm::variable(ty, Variable(995729));
    let narrow = KernelFloatType::Float32;
    let wide = KernelFloatType::Float64;
    let upper = |format: KernelFloatType, operand, endpoint: u64, operator| {
        let literal = format.literal_from_bits(endpoint);
        let condition = KernelTerm::float_compare(format, operator, [operand, literal]).unwrap();
        Proposition::condition_is(StoredConditionTerm::from_root(condition).unwrap(), true)
    };
    let widened = KernelTerm::float_convert(wide, ProgramType::Float32, input.clone()).unwrap();
    let less_than = ComparisonOperator::LessThan;
    let widened_goal = upper(wide, widened, 1.0f64.to_bits(), less_than);
    let adjacent_goal = upper(
        narrow,
        input.clone(),
        u64::from(1.0f32.to_bits() - 1),
        ComparisonOperator::LessEqual,
    );
    let required = upper(
        narrow,
        input.clone(),
        u64::from(1.0f32.to_bits()),
        less_than,
    );
    for goal in [widened_goal, adjacent_goal] {
        for related in [false, true] {
            let mut cost = Vec::new();
            for size in [8, 32, 128] {
                let mut facts = (0..size)
                    .map(|index| {
                        upper(
                            narrow,
                            if related {
                                input.clone()
                            } else {
                                other.clone()
                            },
                            u64::from((index as f32 + 2.0).to_bits()),
                            less_than,
                        )
                    })
                    .collect::<Vec<_>>();
                let missing = PureFactStore::from_ordered(&facts);
                facts.push(required.clone());
                let present = PureFactStore::from_ordered(&facts);
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    assert!(known_bridge_leaf(&goal, &|p| present.pure_known_available(p)));
                    assert!(!known_bridge_leaf(&goal, &|p| missing.pure_known_available(p)));
                });
                cost.push(work);
            }
            assert!(
                cost.windows(2).all(|pair| pair[1] <= 2 * pair[0]),
                "{cost:?}"
            );
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn signed_product_bound_checks_only_the_exact_guards() {
    let _session = VerificationSession::enter();
    let ty = MachineIntegerType::Int32;
    let observed = |id| {
        crate::kernel::test_terms::integer_observation(
            ty,
            crate::kernel::test_terms::int32_var(Variable(id)),
        )
        .unwrap()
    };
    let x = observed(995725);
    let y = observed(995726);
    let maximum = IntegerTerm::constant_i64(i64::from(i32::MAX));
    let goal = le(
        IntegerTerm::Multiply(x.clone().into(), y.into()),
        maximum.clone(),
    );
    let guards =
        crate::kernel::proof::arithmetic_special::positive_divisor_product_guards(&goal, false)
            .unwrap();
    assert_eq!(guards.len(), 2);
    for related in [false, true] {
        let mut cost = Vec::new();
        for size in [8, 32, 128] {
            let mut facts = (0..size)
                .map(|index| {
                    le(
                        if related { x.clone() } else { observed(995727) },
                        IntegerTerm::constant_i64(i64::from(index + 1)),
                    )
                })
                .collect::<Vec<_>>();
            facts.push(guards[0].clone());
            let missing = PureFactStore::from_ordered(&facts);
            facts.push(guards[1].clone());
            let present = PureFactStore::from_ordered(&facts);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(known_bridge_leaf(&goal, &|p| present.pure_known_available(p)));
                assert!(!known_bridge_leaf(&goal, &|p| missing.pure_known_available(p)));
            });
            cost.push(work);
        }
        assert!(
            cost.windows(2).all(|pair| pair[1] <= 2 * pair[0]),
            "{cost:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.4s in the parallel gate"]
fn shift_definedness_bridges_read_only_the_exact_count_bounds() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::test_terms::{
        binary, integer_observation, machine_literal, machine_variable,
    };
    let constant_word = |ty: MachineIntegerType, value: &BigInt| {
        let value = i128::try_from(value).unwrap();
        Some(machine_literal(ty, value as u128 & ty.format().mask()))
    };
    for (signed, unsigned) in [
        (MachineIntegerType::Int32, MachineIntegerType::UInt32),
        (MachineIntegerType::Int64, MachineIntegerType::UInt64),
    ] {
        let _session = VerificationSession::enter();
        let count = machine_variable(unsigned, Variable(995760));
        let other = machine_variable(unsigned, Variable(995761));
        let width = unsigned.format().bits();
        let maximum = signed.format().bounds().1;
        let observe =
            |ty, op, left, right| integer_observation(ty, binary(ty, op, left, right)).unwrap();
        let masked = observe(
            unsigned,
            MachineBinaryOp::BitwiseAnd,
            count.clone(),
            constant_word(unsigned, &(width - 1).into()).unwrap(),
        );
        let mask_goal = equality(
            masked,
            integer_observation(unsigned, count.clone()).unwrap(),
        );
        let shift = |ty, d| {
            observe(
                ty,
                MachineBinaryOp::ShiftRight,
                constant_word(ty, &maximum).unwrap(),
                d,
            )
        };
        let right_shift = shift(signed, count.clone());
        let shift_goal = equality(right_shift.clone(), shift(unsigned, count.clone()));
        let different_count = equality(right_shift, shift(unsigned, other.clone()));
        let shifted_one = observe(
            unsigned,
            MachineBinaryOp::ShiftLeft,
            constant_word(unsigned, &1.into()).unwrap(),
            count.clone(),
        );
        let nonzero_goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::NotEqual
                .written(shifted_one.into(), IntegerTerm::constant_i64(0).into()),
            true,
        );
        let bound = |d: &KernelTerm, endpoint: u32| {
            let endpoint = constant_word(unsigned, &endpoint.into()).unwrap();
            Proposition::condition_is(
                condition_for_operand_views(
                    unsigned,
                    CompareRelation::LessThan,
                    [
                        MachineOperandView::Shared(d),
                        MachineOperandView::Shared(&endpoint),
                    ],
                ),
                true,
            )
        };
        for related in [false, true] {
            let mut expected_work = None;
            for size in [8, 32, 128] {
                let noise = (0..size)
                    .map(|i| bound(if related { &count } else { &other }, width + i + 1))
                    .collect::<Vec<_>>();
                let missing = PureFactStore::from_ordered(&noise);
                let mut premises = noise;
                premises.extend([bound(&count, width), bound(&other, width)]);
                let present = PureFactStore::from_ordered(&premises);
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    for goal in [&mask_goal, &shift_goal] {
                        assert!(known_bridge_leaf(goal, &|p| present.pure_known_available(p)));
                        assert!(!known_bridge_leaf(goal, &|p| missing.pure_known_available(p)));
                    }
                    assert!(
                        !known_bridge_leaf(&different_count, &|p| present.pure_known_available(p))
                    );
                    assert!(known_shifted_one(&nonzero_goal, &|p| present.contains(p)));
                    assert!(!known_shifted_one(&nonzero_goal, &|p| missing.contains(p)));
                });
                let baseline = *expected_work.get_or_insert(work);
                // Indexed lookups can visit a different number of nodes as
                // the fact store grows. A scan of either bucket would exceed
                // this fixed allowance.
                assert!(
                    work <= baseline + 32,
                    "{unsigned:?}, related={related}, facts={size}: {work} > {baseline} + 32"
                );
            }
        }
    }
}

#[test]
fn local_observation_rules_ignore_unrelated_facts_and_related_bound_buckets() {
    for related in [false, true] {
        let _session = VerificationSession::enter();
        let (observed, exact) = operation(MachineIntegerType::Int64, Operation::Add).unwrap();
        let goal = equality(observed, exact.clone());
        let mut costs = Vec::new();
        for size in [8, 32, 128] {
            let mut premises = Vec::new();
            for i in 0..size {
                premises.push(if related {
                    le(
                        exact.clone(),
                        IntegerTerm::Constant(BigInt::from(i) + (BigInt::from(1) << 64usize)),
                    )
                } else {
                    equality(
                        IntegerTerm::var(Variable(996000 + i)),
                        IntegerTerm::var(Variable(997000 + i)),
                    )
                });
            }
            let missing = PureFactStore::from_ordered(&premises);
            premises.extend(bounds(&exact, MachineIntegerType::Int64));
            let facts = PureFactStore::from_ordered(&premises);
            let (accepted, work) = crate::instrumentation::measure_deterministic_work(|| {
                known_bridge_leaf(&goal, &|p| facts.pure_known_available(p))
            });
            assert!(accepted);
            let (_, miss) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(!known_bridge_leaf(&goal, &|p| missing.pure_known_available(p)));
            });
            costs.push(work + miss);
        }
        assert!(
            costs.windows(2).all(|p| p[1] <= 2 * p[0]),
            "related={related}: {costs:?}"
        );
    }
}

#[test]
fn observation_leaves_keep_growing_arithmetic_and_comparison_dags_shared() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int64;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int64), Variable(995720));
        for _ in 0..size {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        let operand =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap());
        let exact = IntegerTerm::Add(operand.clone().into(), operand.clone().into());
        let operation = KernelTerm::machine_binary_shared(
            ty,
            MachineBinaryOp::Add,
            [root.clone(), root.clone()],
        );
        let observed =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, operation).unwrap());
        let guard = KernelTerm::boolean_comparison_raw(
            ty,
            CompareRelation::LessEqual,
            [
                root.clone(),
                KernelTerm::variable(KernelType::Program(ProgramType::Int64), Variable(995721)),
            ],
        );
        let condition = written_guard(BooleanOperandView::Shared(&guard)).unwrap();
        let (_, _, operands) = BooleanOperandView::Shared(&guard).comparison().unwrap();
        let complementary = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            ty,
            CompareRelation::GreaterThan,
            operands,
        );
        let complementary =
            PureFactStore::from_ordered(&[complementary.producer_view().truth_claim(true)]);
        let narrow = MachineIntegerType::UInt8;
        let narrow_arm =
            KernelTerm::machine_cast_shared(MachineCastSpelling::Generic, ty, narrow, root.clone());
        let other_arm =
            KernelTerm::variable(KernelType::Program(ProgramType::Int64), Variable(995722));
        let narrow_other = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            ty,
            narrow,
            other_arm.clone(),
        );
        let narrow_conditional = KernelTerm::machine_if_shared(
            narrow,
            [guard.clone(), narrow_other, narrow_arm.clone()],
        );
        let narrow_comparison = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
            narrow,
            CompareRelation::Equal,
            [narrow_conditional, narrow_arm],
        ))
        .unwrap();
        let narrow_goal = Proposition::condition_is(narrow_comparison.clone(), true);
        let conditional = KernelTerm::machine_if_shared(ty, [guard, root, other_arm.clone()]);
        let conditional =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, conditional).unwrap());
        let other_arm =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, other_arm).unwrap());
        let mut premises = bounds(&exact, ty).to_vec();
        premises.push(Proposition::condition_is(condition, true));
        let facts = PureFactStore::from_ordered(&premises);
        let missing = PureFactStore::from_ordered(&[]);
        let operation_goal = equality(observed, exact);
        let conditional_goal = equality(conditional.clone(), operand);
        let complementary_goal = equality(conditional, other_arm);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..2 {
                assert!(known_bridge_leaf(&operation_goal, &|p| facts.pure_known_available(p)));
                assert!(!known_bridge_leaf(&operation_goal, &|p| missing.pure_known_available(p)));
                assert!(known_bridge_leaf(&conditional_goal, &|p| facts.pure_known_available(p)));
                assert!(known_bridge_leaf(&complementary_goal, &|p| complementary
                    .pure_known_available(p)));
                assert!(!known_bridge_leaf(&conditional_goal, &|p| missing.pure_known_available(p)));
                assert!(known_bridge_leaf(&narrow_goal, &|p| complementary.pure_known_available(p)));
                assert!(
                    !narrow_machine_arm(&narrow_comparison, &|p| missing.pure_known_available(p))
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= 5 * p[0]), "{samples:?}");
}

#[test]
fn neutral_bitwise_leaves_keep_large_operands_shared_without_fact_queries() {
    let mut costs = Vec::new();
    for size in [8, 32, 128, 512] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(996500));
        for _ in 0..size {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        let operand =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap());
        let zero = crate::kernel::test_terms::uint64_literal(0);
        let mut goals = Vec::new();
        for op in [MachineBinaryOp::BitwiseAnd, MachineBinaryOp::BitwiseOr] {
            for parts in [[root.clone(), zero.clone()], [zero.clone(), root.clone()]] {
                let word = KernelTerm::machine_binary_shared(ty, op, parts);
                let observed =
                    IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, word).unwrap());
                let result = if op == MachineBinaryOp::BitwiseAnd {
                    IntegerTerm::constant_i64(0)
                } else {
                    operand.clone()
                };
                goals.push(equality(observed.clone(), result));
                goals.push(equality(observed, IntegerTerm::constant_i64(1)));
            }
        }
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (i, goal) in goals.iter().enumerate() {
                assert_eq!(
                    known_bridge_leaf(goal, &|_| panic!("neutral computation queried facts")),
                    i % 2 == 0
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        costs.push(work);
    }
    assert!(costs.windows(2).all(|p| p[0] == p[1]), "{costs:?}");
}

#[test]
fn finite_float_reflexivity_uses_one_exact_classification() {
    let _session = VerificationSession::enter();
    let float = |id| KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(id));
    let finite = |id| {
        let root = FloatOperandView::Shared(&float(id))
            .evaluated_classification(FloatClassification::Finite);
        Proposition::condition_is(StoredConditionTerm::from_root(root).unwrap(), true)
    };
    let operand = float(996800);
    let comparison = FloatOperandView::Shared(&operand)
        .program_comparison(
            ComparisonOperator::Equal,
            FloatOperandView::Shared(&operand),
        )
        .unwrap();
    let goal = Proposition::condition_is(StoredConditionTerm::from_root(comparison).unwrap(), true);
    let mut costs = Vec::new();
    for size in [8, 32, 128, 512] {
        let mut premises = (0..size).map(|i| finite(997000 + i)).collect::<Vec<_>>();
        let missing = PureFactStore::from_ordered(&premises);
        premises.push(finite(996800));
        let facts = PureFactStore::from_ordered(&premises);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (context, expected) in [(&missing, false), (&facts, true)] {
                let lookups = std::cell::Cell::new(0);
                assert_eq!(
                    known_bridge_leaf(&goal, &|premise| {
                        lookups.set(lookups.get() + 1);
                        assert_eq!(premise, &finite(996800));
                        context.pure_known_available(premise)
                    }),
                    expected
                );
                assert_eq!(lookups.get(), 1);
            }
        });
        costs.push(work);
    }
    assert!(costs.windows(2).all(|p| p[1] <= 2 * p[0]), "{costs:?}");
}

#[test]
fn non_numeric_arm_equations_use_only_the_written_guard() {
    let _session = VerificationSession::enter();
    let guard = crate::kernel::StoredConditionTerm::variable(Variable(998000));
    let a = crate::kernel::StoredConditionTerm::variable(Variable(998001));
    let b = crate::kernel::StoredConditionTerm::variable(Variable(998002));
    let boolean = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::boolean_equal_raw(
            crate::kernel::StoredConditionTerm::boolean_if_raw(guard.clone(), a.clone(), b),
            a,
        ),
        true,
    );
    let variants: std::sync::Arc<[AlgebraicVariantType]> = ["A", "B"]
        .into_iter()
        .map(|name| AlgebraicVariantType {
            name: name.into(),
            fields: vec![],
        })
        .collect::<Vec<_>>()
        .into();
    let key = AlgebraicValueType::Algebraic {
        name: "ConditionalTest".into(),
        arguments: vec![],
    };
    let ty = AlgebraicType {
        rigid: false,
        name: "ConditionalTest".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from([(
            key, variants,
        )]))),
    };
    let constructor = |name: &str| AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: name.into(),
            fields: vec![],
        },
    };
    let a = constructor("A");
    let algebraic = Proposition::Equal(
        Term::Algebraic(
            AlgebraicTerm::if_then_else_stored(guard.clone(), a.clone(), constructor("B")).into(),
        ),
        Term::Algebraic(a.into()),
    );
    let mut costs = Vec::new();
    for size in [8, 32, 128, 512] {
        let unrelated = (0..size)
            .map(|index| {
                crate::kernel::StoredConditionTerm::variable(Variable(998100 + index))
                    .operand_view()
                    .truth_claim(true)
            })
            .collect::<Vec<_>>();
        let contexts = [None, Some(false), Some(true)].map(|polarity| {
            let mut premises = unrelated.clone();
            premises.extend(polarity.map(|polarity| guard.operand_view().truth_claim(polarity)));
            (polarity, PureFactStore::from_ordered(&premises))
        });
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (polarity, facts) in &contexts {
                for goal in [&boolean, &algebraic] {
                    assert_eq!(
                        known_bridge_leaf(goal, &|premise| {
                            assert!(
                                premise == &guard.operand_view().truth_claim(true)
                                    || premise == &guard.operand_view().truth_claim(false)
                            );
                            facts.pure_known_available(premise)
                        }),
                        *polarity == Some(true),
                    );
                }
            }
        });
        costs.push(work);
    }
    assert!(costs.windows(2).all(|p| p[1] <= 2 * p[0]), "{costs:?}");
}

#[test]
fn odd_wrapping_product_reads_only_the_operand_disequality() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt32;
    let word = |id| crate::kernel::test_terms::machine_variable(format, Variable(id));
    let x = word(996901);
    let differs = |operand: KernelTerm, literal: u32| {
        Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                format,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Shared(&operand),
                    crate::kernel::MachineOperandView::Shared(
                        &crate::kernel::test_terms::uint32_literal(literal),
                    ),
                ],
            ),
            false,
        )
    };
    let product = |factor| {
        crate::kernel::test_terms::machine_arithmetic(
            format,
            MachineBinaryOp::Multiply,
            x.clone(),
            crate::kernel::test_terms::uint32_literal(factor),
        )
    };
    let odd = differs(product(3), 0);
    let even = differs(product(2), 0);
    for related in [false, true] {
        let work = [4, 16, 64].map(|size| {
            let mut facts = (0..size)
                .map(|index| {
                    differs(
                        if related {
                            x.clone()
                        } else {
                            word(996910 + u64::from(index))
                        },
                        index + 1,
                    )
                })
                .collect::<Vec<_>>();
            let missing = PureFactStore::from_ordered(&facts);
            facts.push(differs(x.clone(), 0));
            let present = PureFactStore::from_ordered(&facts);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(known_bridge_leaf(&odd, &|p| present.pure_known_available(p)));
                assert!(!known_bridge_leaf(&odd, &|p| missing.pure_known_available(p)));
                assert!(!known_bridge_leaf(&even, &|p| present.pure_known_available(p)));
            });
            work
        });
        assert!(
            work.windows(2).all(|pair| pair[1] <= 2 * pair[0]),
            "{related}: {work:?}"
        );
    }
}
