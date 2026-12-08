#[test]
fn comparison_output_producers_keep_growing_logical_and_integer_roots() {
    let mut baseline = None;
    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut logical = KernelTerm::variable(KernelType::Bool, Variable(10993731));
        let other_logical = KernelTerm::variable(KernelType::Bool, Variable(10993732));
        let mut integer = KernelTerm::variable(KernelType::Integer, Variable(10993733));
        let other_integer = KernelTerm::variable(KernelType::Integer, Variable(10993734));
        for _ in 0..size {
            logical = KernelTerm::boolean_equal_raw([logical.clone(), logical]);
            integer = KernelTerm::integer_operation(
                KernelIntegerOperator::Add,
                vec![integer.clone(), integer],
            )
            .unwrap();
        }
        let expected_logical = KernelTerm::boolean_equal([logical.clone(), other_logical.clone()]);
        let expected_integer = KernelTerm::integer_comparison(
            IntegerComparisonOperator::LessThan,
            [integer.clone(), other_integer.clone()],
        )
        .unwrap();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let logical_output = SpecValue::Shared(logical.clone())
                .comparison(
                    ComparisonOperator::Equal,
                    &SpecValue::Shared(other_logical.clone()),
                )
                .unwrap()
                .unwrap();
            let literal_output = SpecValue::Shared(logical.clone())
                .comparison(
                    ComparisonOperator::Equal,
                    &SpecValue::Native(ProgramValue::bool_constant(true)),
                )
                .unwrap()
                .unwrap();
            let Proposition::ConditionIs(literal_condition, literal_truth) = literal_output else {
                unreachable!();
            };
            assert_eq!(literal_condition.root(), Some(&logical));
            assert!(literal_truth);
            let integer_output = retained_integer_comparison(
                &IntegerResult::from_kernel(integer.clone()),
                IntegerComparisonOperator::LessThan,
                &IntegerResult::from_kernel(other_integer.clone()),
            );
            for _ in 0..32 {
                let Proposition::ConditionIs(value, truth) = logical_output.clone() else {
                    unreachable!();
                };
                assert_eq!(value.root(), Some(&expected_logical));
                assert!(truth);
                assert_eq!(integer_output.0.clone().root(), Some(&expected_integer));
                assert!(integer_output.1);
            }
        });
        for root in [
            &logical,
            &other_logical,
            &integer,
            &other_integer,
            &expected_logical,
            &expected_integer,
        ] {
            assert!(!root.has_cached_native_argument());
        }
        assert_eq!(work, *baseline.get_or_insert(work), "size={size}");
    }
}

#[test]
fn bool_cast_bound_lowering_keeps_constant_work_and_written_operands() {
    let mut baseline = None;
    let format = MachineIntegerType::Int32;
    for depth in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut guard = KernelTerm::variable(KernelType::Bool, Variable(10993736));
        let other = KernelTerm::variable(KernelType::Bool, Variable(10993737));
        for _ in 0..depth {
            guard = KernelTerm::boolean_equal_raw([guard, other.clone()]);
        }
        let cast = KernelTerm::bool_cast(format, guard.clone()).unwrap();
        let bounds = [
            (
                0,
                ComparisonOperator::GreaterEqual,
                CompareRelation::GreaterEqual,
            ),
            (1, ComparisonOperator::LessEqual, CompareRelation::LessEqual),
            (0, ComparisonOperator::Equal, CompareRelation::Equal),
            (1, ComparisonOperator::Equal, CompareRelation::Equal),
        ];
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (bits, operator, relation) in bounds {
                let literal = KernelTerm::machine_word(format, bits);
                let expected = KernelTerm::boolean_comparison_raw(
                    format,
                    relation,
                    [cast.clone(), literal.clone()],
                );
                let Proposition::ConditionIs(comparison, true) = SpecValue::Shared(cast.clone())
                    .comparison(operator, &SpecValue::Shared(literal))
                    .unwrap()
                    .unwrap()
                else {
                    panic!("a positive word comparison");
                };
                assert_eq!(comparison.root(), Some(&expected));
            }
        });
        assert_eq!(work, *baseline.get_or_insert(work), "depth={depth}");
        assert!(!guard.has_cached_native_argument());
        assert!(!cast.has_cached_machine_leaf());
    }
}

#[test]
fn signed_word_bounds_keep_the_written_arithmetic_and_comparison_order() {
    let format = MachineIntegerType::Int32;
    let mut baselines = [[None; 2]; 2];
    for unrelated in [0, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let _ambient = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(10995000 + i)))
            .collect::<Vec<_>>();
        let variable =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(10993746));
        let one = KernelTerm::machine_word(format, 1);
        let zero = KernelTerm::machine_word(format, 0);
        for (index, operator) in [MachineBinaryOp::Add, MachineBinaryOp::Subtract]
            .into_iter()
            .enumerate()
        {
            let arithmetic = KernelTerm::machine_binary_shared(
                format,
                operator,
                [variable.clone(), one.clone()],
            );
            for (order, operands) in [
                [arithmetic.clone(), zero.clone()],
                [zero.clone(), arithmetic.clone()],
            ]
            .into_iter()
            .enumerate()
            {
                let expected = KernelTerm::boolean_comparison_raw(
                    format,
                    CompareRelation::LessEqual,
                    operands.clone(),
                );
                let [left, right] = operands.map(SpecValue::Shared);
                let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                    left.comparison(ComparisonOperator::LessEqual, &right)
                        .unwrap()
                        .unwrap()
                });
                let Proposition::ConditionIs(condition, true) = result else {
                    panic!("a positive word bound");
                };
                assert_eq!(condition.root(), Some(&expected));
                assert_eq!(
                    work,
                    *baselines[index][order].get_or_insert(work),
                    "unrelated={unrelated}"
                );
                assert!(!arithmetic.has_cached_machine_leaf());
                assert!(!expected.has_cached_native_argument());
            }
        }
    }
}

#[test]
fn float_comparisons_and_ternary_guards_read_shared_dags_in_linear_work() {
    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            for constant in [false, true] {
                let mut root = if constant {
                    KernelTermImport::default().argument(&PureFunctionArgument::Value(
                        format.value(match format {
                            KernelFloatType::Float32 => {
                                OldMachineTerm::uint32_constant(0x3f80_0000)
                            }
                            KernelFloatType::Float64 => {
                                OldMachineTerm::uint64_constant(0x3ff0_0000_0000_0000)
                            }
                        }),
                    ))
                } else {
                    KernelTerm::variable(
                        KernelType::Program(format.program_type()),
                        Variable(10993735),
                    )
                };
                for _ in 0..size {
                    root = KernelTerm::float_binary(
                        format,
                        FloatBinaryOperator::Add,
                        [root.clone(), root],
                    )
                    .unwrap();
                }
                let exports = KernelTermExport::float_export_count();
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    let output = SpecValue::Shared(root.clone())
                        .comparison(ComparisonOperator::Equal, &SpecValue::Shared(root.clone()))
                        .unwrap()
                        .unwrap();
                    let Proposition::ConditionIs(condition, truth) = output else {
                        unreachable!();
                    };
                    assert!(truth);
                    let retained = condition.root().unwrap();
                    let KernelTermNode::FloatIdentity { arguments, .. } = retained.node() else {
                        panic!("shared floating-point identity");
                    };
                    assert_eq!(arguments, &[root.clone(), root.clone()]);
                });
                let (claim, guard_work) =
                    crate::instrumentation::measure_deterministic_work(|| {
                        SpecValue::Shared(root.clone())
                            .program_truth_claim()
                            .unwrap()
                    });
                let Proposition::ConditionIs(zero, false) = claim else {
                    panic!("truth tests whether the operand is nonzero")
                };
                let zero = zero.root().expect("shared zero test");
                if constant {
                    assert!(matches!(zero.node(), KernelTermNode::BoolLiteral(false)));
                } else {
                    assert!(matches!(zero.node(), KernelTermNode::FloatClassify {
                        classification: FloatClassification::Zero, operand, ..
                    } if operand == &root));
                }
                assert!(
                    guard_work <= 4 * size + 16,
                    "size={size} guard_work={guard_work}"
                );
                assert_eq!(KernelTermExport::float_export_count(), exports);
                assert!(!root.has_cached_native_argument());
                assert!(
                    work <= 128 * size + 256,
                    "size={size} constant={constant} work={work}"
                );
            }
        }
    }
}

#[test]
fn float_identity_rewrite_visits_shared_arithmetic_once() {
    use crate::kernel::proof::term_rewrite::TermRewrite;

    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let variable =
            |id| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id));
        let from = variable(10993764);
        let to = variable(10993765);
        let square_dag = |mut root: KernelTerm| {
            for _ in 0..size {
                root = KernelTerm::float_binary(
                    format,
                    FloatBinaryOperator::Multiply,
                    [root.clone(), root],
                )
                .unwrap();
            }
            root
        };
        let goal = KernelTerm::float_classify(
            format,
            FloatClassification::Finite,
            square_dag(from.clone()),
        )
        .unwrap();
        let expected =
            KernelTerm::float_classify(format, FloatClassification::Finite, square_dag(to.clone()))
                .unwrap();
        let proposition =
            |root| Proposition::condition_is(StoredConditionTerm::from_root(root).unwrap(), true);
        let goal = proposition(goal);
        let mut rewrite = TermRewrite::for_float_exact(
            FloatOperandView::Shared(&from),
            FloatOperandView::Shared(&to),
        );
        let (rewritten, work) =
            crate::instrumentation::measure_deterministic_work(|| rewrite.proposition(&goal));
        assert!(rewrite.refusal().is_none());
        assert_eq!(rewritten, proposition(expected));
        assert!(work <= 128 * size + 256, "size={size} work={work}");
    }
}
