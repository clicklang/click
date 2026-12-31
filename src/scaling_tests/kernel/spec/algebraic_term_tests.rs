// Scaling tests of `src/kernel/spec.rs` (module `algebraic_term_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn int32_match_comparison_keeps_shared_constructor_payloads() {
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = maybe_type();
        let mut field =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999763));
        for _ in 0..size {
            field = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [field.clone(), field],
            );
        }
        let constructor =
            crate::kernel::KernelConstructor::fixture(ty, "Some".into(), vec![field]).into_term();
        let matched = KernelMatch::fixture(
            KernelType::Program(ProgramType::Int32),
            constructor,
            vec![
                KernelMatchArm::import(
                    &mut KernelTermImport::default(),
                    "None",
                    &[],
                    roots::int32_literal(7),
                    &Default::default(),
                ),
                KernelMatchArm::import(
                    &mut KernelTermImport::default(),
                    "Some",
                    &[AlgebraicValue::Program(crate::kernel::int32(
                        crate::kernel::StoredMachineTerm::variable(
                            crate::kernel::MachineIntegerType::Int32,
                            Variable(999764),
                        ),
                    ))],
                    KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999764)),
                    &Default::default(),
                ),
            ],
        )
        .unwrap()
        .into_term();
        for (operator, relation) in [
            (ComparisonOperator::Equal, CompareRelation::Equal),
            (ComparisonOperator::LessThan, CompareRelation::LessThan),
        ] {
            let exports = KernelTermExport::algebraic_export_count();
            let (goal, work) = crate::instrumentation::measure_deterministic_work(|| {
                SpecValue::Shared(matched.clone())
                    .comparison_in(operator, &int32(7).into(), false)
                    .unwrap()
                    .unwrap()
            });
            let Proposition::ConditionIs(condition, true) = goal else {
                panic!("machine comparison");
            };
            assert!(matches!(
                condition.root().unwrap().node(),
                KernelTermNode::BoolCompare { relation: found, arguments, .. }
                        if *found == relation && arguments[0] == matched
            ));
            assert_eq!(KernelTermExport::algebraic_export_count(), exports);
            assert!(work <= 24, "size={size} work={work}");
        }
    }
}

#[test]
fn nested_pure_algebraic_matches_keep_known_constructors() {
    for size in [8, 24, 48] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = maybe_type();
        let constructor = SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node: SpecAlgebraicExpressionNode::Constructor {
                variant: "None".into(),
                fields: vec![],
            },
        };
        let mut expression = constructor.clone();
        for _ in 0..size {
            expression = SpecAlgebraicExpression {
                algebraic_type: ty.clone(),
                node: SpecAlgebraicExpressionNode::Match {
                    scrutinee: Box::new(constructor.clone()),
                    arms: vec![
                        SpecAlgebraicResultMatchArm {
                            variant: "None".into(),
                            bindings: vec![],
                            binding_types: vec![],
                            binding_variables: vec![],
                            body: Box::new(expression),
                        },
                        SpecAlgebraicResultMatchArm {
                            variant: "Some".into(),
                            bindings: vec!["value".into()],
                            binding_types: vec![AlgebraicValueType::Program(ProgramType::Int32)],
                            binding_variables: vec![None],
                            body: Box::new(constructor.clone()),
                        },
                    ],
                },
            };
        }
        let exports = KernelTermExport::algebraic_export_count();
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut execution = ExecutionBudget::new();
            let mut budget = SpecEvaluation::logical(&mut execution);
            budget.retain_known_matches = true;
            evaluate_spec_algebraic_at_state_in(
                &ExecutionState::new(),
                &expression,
                None,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap()
        });
        let mut root = paths[0].value.root();
        for _ in 0..size {
            let KernelTermNode::Match(matched) = root.node() else {
                panic!("expected a retained match at size {size}");
            };
            assert!(matches!(
                matched.arguments[0].node(),
                KernelTermNode::Constructor(_)
            ));
            root = &matched.arguments[1];
        }
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(work <= 256 * size + 128, "size={size} work={work}");
    }
}

#[test]
fn algebraic_integer_match_scales_with_nested_depth() {
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
        name: "Box".into(),
        fields: vec![AlgebraicValueType::Integer],
    }]
    .into();
    let ty = AlgebraicType::test_definition(
        AlgebraicValueType::application("Box".into(), vec![]),
        variants,
    );
    let mut previous = None;
    for depth in [8, 16, 32, 64] {
        let mut expression = SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node: SpecAlgebraicExpressionNode::Constructor {
                variant: "Box".into(),
                fields: vec![SpecAlgebraicValue::Integer(SpecIntegerExpression::Term(
                    IntegerTerm::var(Variable(100_000 + depth as u64 - 1)).into(),
                ))],
            },
        };
        for level in (0..depth).rev() {
            expression = SpecAlgebraicExpression {
                algebraic_type: ty.clone(),
                node: SpecAlgebraicExpressionNode::Match {
                    scrutinee: Box::new(SpecAlgebraicExpression {
                        algebraic_type: ty.clone(),
                        node: SpecAlgebraicExpressionNode::Variable(Variable(
                            200_000 + level as u64,
                        )),
                    }),
                    arms: vec![SpecAlgebraicResultMatchArm {
                        variant: "Box".into(),
                        bindings: vec![format!("n{level}").into()],
                        binding_types: vec![AlgebraicValueType::Integer],
                        binding_variables: vec![Some(Variable(100_000 + level as u64))],
                        body: Box::new(expression),
                    }],
                },
            };
        }
        let mut execution = ExecutionBudget::new();
        let mut budget = SpecEvaluation::logical(&mut execution);
        let exports = KernelTermExport::algebraic_export_count();
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_spec_algebraic_at_state_in(
                &ExecutionState::new(),
                &expression,
                None,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap()
        });
        assert!(
            budget.integer_bindings.is_empty(),
            "arm scopes must be restored"
        );
        assert_eq!(paths.len(), 1);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        let AlgebraicResult::Shared(mut value) = paths[0].value.clone() else {
            panic!("retained result");
        };
        let mut last_binding = None;
        for _ in 0..depth {
            let crate::kernel::KernelTermNode::Match(matched) = value.node() else {
                panic!("expected nested common match");
            };
            let crate::kernel::KernelTermNode::Variable(variable) =
                matched.arms[0].bindings[0].node()
            else {
                panic!("Integer declaration");
            };
            last_binding = Some(AlgebraicValue::Integer(IntegerTerm::var(*variable)));
            value = matched.arguments[1].clone();
        }
        let crate::kernel::KernelTermNode::Constructor(constructor) = value.node() else {
            panic!("common constructor");
        };
        assert_eq!(constructor.algebraic_type, ty);
        assert_eq!(constructor.variant, "Box");
        assert_eq!(constructor.fields.len(), 1);
        let AlgebraicValue::Integer(binding) = last_binding.unwrap() else {
            unreachable!();
        };
        assert_eq!(
            constructor.fields[0],
            KernelTermImport::default().integer(&binding.into())
        );
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        let (native, export_work) = crate::instrumentation::measure_deterministic_work(|| {
            paths[0].value.clone().into_native_compat()
        });
        assert!(matches!(native.node, AlgebraicTermNode::Match { .. }));
        assert!(
            export_work <= 20 * depth + 20,
            "depth={depth}, export work={export_work}"
        );
        assert!(work <= 256 * depth + 128, "depth {depth}: {work}");
        if let Some(previous) = previous {
            assert!(
                work <= previous * 5 / 2 + 64,
                "nested match work must remain linear: {previous} -> {work}"
            );
        }
        previous = Some(work);
    }
}

#[test]
fn signed_match_definedness_does_not_scan_constructor_facts() {
    for related in [false, true] {
        let mut work = Vec::new();
        for size in [8u64, 16, 32, 64] {
            let mut context = PureFactContext::new();
            let constructor = maybe_constructor(Some(int32(7)));
            for index in 0..size {
                let right = if related && index > 0 {
                    maybe_variable(Variable(1_000 + index - 1))
                } else {
                    constructor.clone()
                };
                context = context.assume_proposition(Proposition::Equal(
                    Term::Algebraic(maybe_variable(Variable(1_000 + index)).into()),
                    Term::Algebraic(right.into()),
                ));
            }
            let expression = signed_value_or_match(Variable(1_000 + size - 1));
            let (paths, measured) = crate::instrumentation::measure_deterministic_work(|| {
                evaluate_spec_expression_paths_with_loop_entry_in(
                    &ExecutionState::new(),
                    &expression,
                    None,
                    &context,
                    &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
                )
                .unwrap()
            });
            assert_eq!(paths.len(), 1);
            assert!(!paths[0].obligations.is_empty());
            work.push(measured);
        }
        assert!(
            work.windows(2)
                .all(|pair| pair[1] <= pair[0] + pair[0] / 4 + 16),
            "related={related}, work={work:?}"
        );
    }
}

#[test]
fn nested_algebraic_calls_retain_shared_arguments_with_linear_work() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = maybe_type();
        let mut expression = SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node: SpecAlgebraicExpressionNode::Variable(Variable(999705)),
        };
        for _ in 0..size {
            expression = SpecAlgebraicExpression {
                algebraic_type: ty.clone(),
                node: SpecAlgebraicExpressionNode::PureFunctionApplication {
                    call: crate::kernel::SpecPureCall::fixture(
                        "nested_algebraic_call".into(),
                        crate::kernel::KernelType::Algebraic(ty.clone()),
                        vec![SpecPureFunctionArgument::Algebraic(expression)],
                    ),
                },
            };
        }
        let mut execution = ExecutionBudget::new();
        let mut budget = SpecEvaluation::logical(&mut execution);
        let exports = KernelTermExport::algebraic_export_count();
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_spec_algebraic_at_state_in(
                &ExecutionState::new(),
                &expression,
                None,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap()
        });
        assert_eq!(paths.len(), 1);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(work <= 100 * size + 100, "size={size} work={work}");
        let AlgebraicResult::Shared(mut root) = paths[0].value.clone() else {
            panic!("retained call");
        };
        for _ in 0..size {
            let KernelTermNode::AlgebraicCall(call) = root.node() else {
                panic!("nested common call");
            };
            assert_eq!(call.shared_machine_arguments, vec![None]);
            root = call.arguments[0].clone();
        }
        assert!(
            matches!(root.node(), KernelTermNode::Variable(variable) if *variable == Variable(999705))
        );
    }
}

#[test]
fn nested_algebraic_conditionals_retain_branches_with_linear_work() {
    for size in [8, 16, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = maybe_type();
        let leaf = SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node: SpecAlgebraicExpressionNode::Variable(Variable(999725)),
        };
        let mut expression = SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node: SpecAlgebraicExpressionNode::Variable(Variable(999726)),
        };
        for _ in 0..size {
            expression = SpecAlgebraicExpression {
                algebraic_type: ty.clone(),
                node: SpecAlgebraicExpressionNode::If {
                    condition: Box::new(SpecProposition::IntegerComparison {
                        left: SpecIntegerExpression::Term(
                            IntegerTerm::var(Variable(999727)).into(),
                        ),
                        operator: IntegerComparisonOperator::Equal,
                        right: SpecIntegerExpression::Term(IntegerTerm::constant_i64(0).into()),
                    }),
                    then_branch: Box::new(expression),
                    else_branch: Box::new(leaf.clone()),
                },
            };
        }
        let mut execution = ExecutionBudget::new();
        let mut budget = SpecEvaluation::logical(&mut execution);
        let exports = KernelTermExport::algebraic_export_count();
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_spec_algebraic_at_state_in(
                &ExecutionState::new(),
                &expression,
                None,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap()
        });
        assert_eq!(paths.len(), 1);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(work <= 200 * size + 200, "size={size} work={work}");
        let AlgebraicResult::Shared(mut root) = paths[0].value.clone() else {
            panic!("retained conditional")
        };
        for _ in 0..size {
            let KernelTermNode::If { arguments } = root.node() else {
                panic!("nested conditional")
            };
            root = arguments[1].clone();
        }
        assert!(
            matches!(root.node(), KernelTermNode::Variable(variable) if *variable == Variable(999726))
        );
    }
}

#[test]
fn algebraic_constructor_handoffs_do_not_export_growing_fields() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let inner = maybe_type();
        let outer = envelope_type(&inner);
        let mut field =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999763));
        for _ in 0..size {
            field = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [field.clone(), field],
            );
        }
        let root =
            crate::kernel::KernelConstructor::fixture(inner.clone(), "Some".into(), vec![field])
                .into_term();
        let mut values = crate::persistent::PersistentMap::default();
        values.insert("seed".into(), root.clone());
        let expression = SpecAlgebraicExpression {
            algebraic_type: outer,
            node: SpecAlgebraicExpressionNode::Constructor {
                variant: "Present".into(),
                fields: vec![SpecAlgebraicValue::Algebraic(SpecAlgebraicExpression {
                    algebraic_type: inner,
                    node: SpecAlgebraicExpressionNode::Binding("seed".into()),
                })],
            },
        };
        let state = ExecutionState::new();
        let scope = SpecScope {
            values: Some(&values),
            ..SpecScope::unbound(&state, None)
        };
        let exports = (
            KernelTermExport::algebraic_export_count(),
            KernelTermExport::machine_export_count(),
        );
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_spec_algebraic_at_state_with_bindings_in(
                scope,
                &expression,
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
            )
            .unwrap()
        });
        let AlgebraicResult::Shared(result) = &paths[0].value else {
            panic!("retained result");
        };
        let KernelTermNode::Constructor(constructor) = result.node() else {
            panic!("constructor");
        };
        assert_eq!(constructor.fields, vec![root]);
        assert_eq!(
            (
                KernelTermExport::algebraic_export_count(),
                KernelTermExport::machine_export_count()
            ),
            exports
        );
        assert!(work < 100, "size={size} work={work}");
    }
}

#[test]
fn algebraic_proposition_handoffs_keep_growing_scrutinees_without_export() {
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = maybe_type();
        let plain = KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(998_310));
        let guard = KernelTerm::variable(KernelType::Bool, Variable(998_311));
        let mut shared = plain.clone();
        for _ in 0..size {
            shared = KernelTerm::written_conditional([guard.clone(), shared.clone(), shared])
                .expect("typed algebraic arms");
        }
        let state = ExecutionState::new();
        let mut values = crate::persistent::PersistentMap::default();
        values.insert("adt".into(), shared.clone());
        let scope = SpecScope {
            values: Some(&values),
            ..SpecScope::unbound(&state, None)
        };
        let left = SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node: SpecAlgebraicExpressionNode::Binding("adt".into()),
        };
        let right = SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node: SpecAlgebraicExpressionNode::Variable(Variable(998_310)),
        };
        let exports = KernelTermExport::algebraic_export_count();
        let assumptions = PureFactContext::new();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut execution = ExecutionBudget::new();
            let paths = lower_spec_algebraic_comparison_at_state_in(
                scope,
                &left,
                true,
                &right,
                &assumptions,
                &mut SpecEvaluation::logical(&mut execution),
            )
            .unwrap();
            let [path] = paths.as_slice() else {
                panic!("one equality path")
            };
            let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) =
                &path.proposition
            else {
                panic!("evaluated algebraic equality")
            };
            assert_eq!(left.root(), Some(&shared));
            assert_eq!(right.root(), Some(&plain));

            let shared_operand = SpecAlgebraicExpression {
                algebraic_type: ty.clone(),
                node: SpecAlgebraicExpressionNode::Binding("adt".into()),
            };
            let mut execution = ExecutionBudget::new();
            let paths = lower_spec_algebraic_comparison_at_state_in(
                scope,
                &shared_operand,
                true,
                &shared_operand,
                &assumptions,
                &mut SpecEvaluation::logical(&mut execution),
            )
            .unwrap();
            let [path] = paths.as_slice() else {
                panic!("one reflexive equality path")
            };
            assert!(matches!(path.proposition, Proposition::Equal(..)));
            assert!(crate::kernel::proof::fact_reasoning::computes_leaf(
                &path.proposition
            ));

            let mut execution = ExecutionBudget::new();
            let cases = algebraic_case_paths_in(
                &AlgebraicResult::Shared(shared.clone()),
                &mut SpecEvaluation::logical(&mut execution),
            )
            .unwrap();
            assert_eq!(cases.len(), ty.variants().len());
            for case in cases {
                assert_eq!(case.facts.len(), 1);
                let fact = &case.facts[0];
                let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) =
                    fact.proposition()
                else {
                    panic!("algebraic case equation")
                };
                assert_eq!(left.root(), Some(&shared));
                assert!(
                    matches!(right.root().unwrap().node(), KernelTermNode::Constructor(constructor) if constructor.variant == case.variant)
                );
            }
        });
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(!shared.has_cached_native_argument());
        assert!(work <= 24 * size + 512, "size={size} work={work}");
    }
}

#[test]
fn a_single_constructor_path_consumes_each_field_once() {
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = AlgebraicType::single(
            "Row".into(),
            vec![],
            vec![AlgebraicVariantType {
                name: "Row".into(),
                fields: vec![AlgebraicValueType::Integer; count],
            }]
            .into(),
        )
        .unwrap();
        let field = SpecAlgebraicValue::Integer(SpecIntegerExpression::Term(
            IntegerTerm::constant_i64(7).into(),
        ));
        let expression = SpecAlgebraicExpression {
            algebraic_type: ty,
            node: SpecAlgebraicExpressionNode::Constructor {
                variant: "Row".into(),
                fields: vec![field; count],
            },
        };
        let state = ExecutionState::new();
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_spec_algebraic_at_state_with_bindings_in(
                SpecScope::unbound(&state, None),
                &expression,
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
            )
            .unwrap()
        });
        assert_eq!(paths.len(), 1);
        let KernelTermNode::Constructor(value) = paths[0].value.root().node() else {
            panic!("expected retained row");
        };
        assert_eq!(value.fields.len(), count);
        assert!(value.fields.iter().all(|field| field == &value.fields[0]));
        assert!(work >= count);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= 5 * pair[0], "{samples:?}");
    }
}

/// A generated match binder has no program storage. Materializing its
/// value in a constructor should inspect only the expression's free names.
#[test]
fn constructors_read_generated_fields_without_visiting_the_environment() {
    let mut costs = Vec::new();
    for n in [16_u32, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut values = crate::persistent::PersistentMap::default();
        for i in 0..n {
            values.insert(
                crate::kernel::GeneratedBinderId::fresh().binding_name(),
                roots::int32_literal(i),
            );
        }
        let field = crate::kernel::GeneratedBinderId::fresh().binding_name();
        let value = roots::int32_literal(1042);
        values.insert(field.clone(), value.clone());
        let expression = SpecExpression::ProgramExpression(ProgramExpression::EnumConstruct {
            enum_type: TypeParameterName::of(&maybe_type()),
            variant: "Some".into(),
            fields: vec![ProgramExpression::Variable(field)],
        });
        let state = ExecutionState::new();
        let scope = SpecScope {
            values: Some(&values),
            ..SpecScope::unbound(&state, None)
        };
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                &expression,
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
            )
            .unwrap()
        });
        assert_eq!(paths.len(), 1);
        let KernelTermNode::Constructor(c) = paths[0].value.shared().unwrap().node() else {
            panic!("expected a retained constructor");
        };
        assert_eq!(c.fields, vec![value]);
        costs.push(work);
    }
    assert!(costs.iter().all(|work| *work <= costs[0] + 8), "{costs:?}");
}

/// A total projection is one logical match, independent of unrelated
/// locals. Growing the declaration adds exactly one body per variant.
#[test]
fn projecting_unknown_tags_scales_with_the_selected_declaration() {
    for direct in [false, true] {
        let mut costs = Vec::new();
        let mut fixed = Vec::new();
        for n in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let output = TypeParameterName::of(&maybe_type());
            let element = if direct {
                ProgramType::Int32.ptr()
            } else {
                ProgramType::Int32
            };
            let mut state = ExecutionState::new();
            for i in 0..n {
                state
                    .locals
                    .set(format!("unrelated{i}"), ProgramValue::bool_constant(true));
            }
            let run = |variants: usize| {
                let mut cases = (0..variants)
                    .map(|i| AlgebraicVariantType {
                        name: format!("Branch{i}"),
                        fields: if !direct && i % 2 == 0 {
                            vec![]
                        } else {
                            vec![AlgebraicValueType::Program(element)]
                        },
                    })
                    .collect::<Vec<_>>();
                cases.push(AlgebraicVariantType {
                    name: "Hit".into(),
                    fields: vec![AlgebraicValueType::Program(element)],
                });
                let input = AlgebraicType::test_definition(
                    AlgebraicValueType::application(format!("Reply{variants}"), Vec::new()),
                    cases.into(),
                );
                let value =
                    KernelTerm::variable(KernelType::Algebraic(input.clone()), Variable(998791));
                let expression = ProgramExpression::EnumProject {
                    value: Box::new(ProgramExpression::value(SpecValue::Shared(value.clone()))),
                    projection: std::sync::Arc::new(EnumProjection {
                        path: vec![ProjectionNode {
                            datatype: input.name().into(),
                            variants: input
                                .variants()
                                .iter()
                                .map(|v| (v.name.clone(), v.fields.len()))
                                .collect(),
                            cases: (0..=variants)
                                .map(|i| {
                                    if direct {
                                        ProjectionCase::Pass(0)
                                    } else if i < variants && i % 2 == 0 {
                                        ProjectionCase::Empty
                                    } else {
                                        ProjectionCase::Wrap(0)
                                    }
                                })
                                .collect(),
                        }]
                        .into(),
                        output: if direct {
                            ProjectionOutput::Field
                        } else {
                            ProjectionOutput::Repack {
                                ty: output,
                                present: "Some".into(),
                                absent: "None".into(),
                            }
                        },
                    }),
                };
                let (paths, cost) = crate::instrumentation::measure_deterministic_work(|| {
                    crate::kernel::eval::evaluate_expression_value_paths(
                        &state,
                        &expression,
                        &PureFactContext::new(),
                        &mut ExecutionBudget::new(),
                    )
                    .unwrap()
                });
                assert_eq!(paths.len(), 1);
                let ExpressionOutcome::Value(result) = &paths[0].outcome else {
                    panic!("a projection must not test the tag")
                };
                let root = if direct {
                    let pointer = result.pointer().unwrap();
                    assert_eq!(pointer.program_type(), element);
                    let AddressBase::Match(source) = &pointer.address().base else {
                        panic!("expected a retained pointer projection");
                    };
                    source.term().clone()
                } else {
                    result.algebraic().unwrap()
                };
                let KernelTermNode::Match(branches) = root.node() else {
                    panic!("expected a retained match");
                };
                assert_eq!(branches.arguments[0], value);
                assert_eq!(branches.arms.len(), variants + 1);
                assert!(paths[0].facts.is_empty() && paths[0].obligations.is_empty());
                cost
            };
            fixed.push(run(2));
            costs.push(run(n));
        }
        for pair in costs.windows(2) {
            assert!(pair[1] > pair[0] && pair[1] <= 5 * pair[0], "{costs:?}");
        }
        assert!(fixed[2] <= fixed[0] + 8, "{fixed:?}");
    }
}

/// Allocate exactly the fields of the returned product. Other datatypes
/// of any arity keep their opaque result and require no field traversal
/// at the call. Even two different field names may denote one address.
#[test]
fn symbolic_pointer_products_bind_fields_without_assuming_separation() {
    let mut costs = Vec::new();
    for n in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = ProgramType::Int32.ptr();
        let product = |address: bool| {
            let mut fields = vec![AlgebraicValueType::Program(ProgramType::UInt64); n];
            if address {
                fields[n - 2..].fill(AlgebraicValueType::Program(pointer));
            }
            let ty = AlgebraicType::test_definition(
                AlgebraicValueType::application(format!("Product{n}Addr{address}"), Vec::new()),
                vec![AlgebraicVariantType {
                    name: "Product".into(),
                    fields,
                }]
                .into(),
            );
            TypeParameterName::of(&ty)
        };
        let plain = product(false);
        let name = product(true);
        let ((value, next), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                symbolic_pointer_product(plain, || panic!("plain product"))
                    .unwrap()
                    .is_none()
            );
            let mut next = 100_000;
            let value = symbolic_pointer_product(name, || {
                crate::instrumentation::record_deterministic_work(1);
                next += 1;
                Ok(Variable(next))
            })
            .unwrap()
            .unwrap();
            (value, next)
        });
        assert_eq!(next, 100_000 + n as u64);
        let ProgramValue::Parameter(term) = value else {
            panic!("expected a product")
        };
        let AlgebraicTermNode::Constructor { fields, .. } = term.node else {
            panic!("expected fields")
        };
        assert_eq!(fields.len(), n);
        let address = |index: usize| {
            let AlgebraicValue::Program(ProgramValue::Pointer(value)) = &fields[index] else {
                panic!("expected an address")
            };
            value.address().clone()
        };
        let left = address(n - 2);
        let right = address(n - 1);
        assert_eq!(left, Address::symbolic(Variable(next - 1)));
        assert_eq!(right, Address::symbolic(Variable(next)));
        assert!(!left.base.proven_distinct(&right.base));
        costs.push(work);
    }
    for pair in costs.windows(2) {
        assert!(pair[1] > pair[0] && pair[1] <= pair[0] * 5, "{costs:?}");
    }
}
