use super::*;
use crate::kernel::VerificationSession;

#[test]
fn float_ternary_guards_select_the_branch_for_zero_and_nan() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new();
    for (format, carrier, zero, nan) in [
        (
            KernelFloatType::Float32,
            MachineIntegerType::UInt32,
            0x80000000,
            0x7fc00001,
        ),
        (
            KernelFloatType::Float64,
            MachineIntegerType::UInt64,
            0x8000000000000000,
            0x7ff8000000000001,
        ),
    ] {
        let zero = format.written_literal(carrier, zero);
        let nan = format.written_literal(carrier, nan);
        let selected_zero = KernelTerm::conditional_raw(
            KernelType::Program(format.program_type()),
            [KernelTerm::boolean_literal(true), zero.clone(), nan.clone()],
        );
        for (guard, expected) in [(zero, 9), (nan, 7), (selected_zero, 9)] {
            let expression = ProgramExpression::Ternary {
                condition: Box::new(ProgramExpression::value(format.retain(guard))),
                then_branch: Box::new(crate::kernel::program_expression::int32_literal(7)),
                else_branch: Box::new(crate::kernel::program_expression::int32_literal(9)),
            };
            let paths = evaluate_spec_program_expression_paths_in(
                SpecScope::unbound(&state, None),
                &expression,
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
                false,
            )
            .unwrap();
            let [path] = paths.as_slice() else {
                panic!("one selected branch")
            };
            assert_eq!(
                path.value.native().as_ref(),
                &crate::kernel::test_terms::int32_literal_value(expected)
            );
        }
    }
}

#[test]
fn float_classification_lowering_preserves_native_selections_and_symbolic_calls() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let lower = |source, native| {
            let mut execution = ExecutionBudget::new();
            let mut budget = SpecEvaluation::logical(&mut execution);
            budget.machine_result_production_disabled = native;
            let paths = lower_spec_float_classification_proposition_at_state_in(
                SpecScope::unbound(&state, None),
                &SpecExpression::value(format.retain(source)),
                FloatClassification::Zero,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap();
            let [path] = paths.as_slice() else {
                panic!("one classification path")
            };
            let Proposition::ConditionIs(condition, true) = &path.proposition else {
                panic!("expected a positive condition")
            };
            condition
                .root()
                .expect("shared classification output")
                .clone()
        };
        let zero = match format {
            KernelFloatType::Float32 => {
                format.written_literal(MachineIntegerType::UInt32, 0x80000000)
            }
            KernelFloatType::Float64 => format.literal_from_bits(0x8000000000000000),
        };
        let ty = KernelType::Program(format.program_type());
        let selection = KernelTerm::conditional_raw(
            ty.clone(),
            [
                KernelTerm::boolean_literal(true),
                zero,
                KernelTerm::variable(ty, Variable(10993749)),
            ],
        );
        assert_eq!(
            lower(selection.clone(), true),
            KernelTerm::boolean_literal(true)
        );
        assert!(matches!(
            lower(selection, false).node(),
            KernelTermNode::FloatClassify { .. }
        ));

        let source = OldMachineTerm::ClickFunctionApplication {
            name: "classification_operand".into(),
            arguments: vec![PureFunctionArgument::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(
                    17,
                )),
            ))],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let operand = KernelTerm::float_call(
            format,
            "classification_operand".into(),
            vec![(
                KernelTerm::written_machine_literal(MachineIntegerType::UInt32, 17),
                None,
            )],
        );
        let condition = lower(operand.clone(), true);
        assert_eq!(condition, lower(operand, false));
        let expected = match format {
            KernelFloatType::Float32 => crate::kernel::KernelFloatType::Float32
                .classification(source, FloatClassification::Zero),
            KernelFloatType::Float64 => crate::kernel::KernelFloatType::Float64
                .classification(source, FloatClassification::Zero),
        };
        assert_eq!(
            KernelTermExport::stored_condition(&condition).unwrap(),
            expected
        );
    }
}

#[test]
fn float_comparison_lowering_preserves_symbolic_operator_polarity() {
    let _session = VerificationSession::enter();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let left = OldMachineTerm::var(Variable(1008100));
        let right = OldMachineTerm::var(Variable(1008101));
        for operator in [
            ComparisonOperator::Equal,
            ComparisonOperator::NotEqual,
            ComparisonOperator::LessThan,
            ComparisonOperator::LessEqual,
            ComparisonOperator::GreaterThan,
            ComparisonOperator::GreaterEqual,
        ] {
            let equal = operator == ComparisonOperator::Equal;
            let identity = matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            );
            let condition = if identity {
                FloatCondition::Identity {
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                }
            } else {
                FloatCondition::Comparison {
                    operator,
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                }
            };
            let condition = format.written_predicate(&condition);
            assert_eq!(
                program_value_comparison_proposition(
                    &format.retain(crate::kernel::KernelTerm::variable(
                        crate::kernel::KernelType::Program(format.program_type()),
                        Variable(1008100)
                    )),
                    operator,
                    &format.retain(crate::kernel::KernelTerm::variable(
                        crate::kernel::KernelType::Program(format.program_type()),
                        Variable(1008101)
                    ))
                ),
                Some(Proposition::condition_is(condition, !identity || equal))
            );
        }
    }
}

#[test]
fn float_comparison_keeps_the_widened_operand_in_its_written_position() {
    let _session = VerificationSession::enter();
    let narrow = crate::kernel::float32(Variable(10993750));
    let wide = crate::kernel::float64(Variable(10993751));
    for (left, right, widened) in [(&narrow, &wide, 0), (&wide, &narrow, 1)] {
        let Some(Proposition::ConditionIs(condition, true)) =
            program_value_comparison_proposition(left, ComparisonOperator::LessThan, right)
        else {
            panic!("expected a positive float comparison");
        };
        let KernelTermNode::FloatCompare {
            format: KernelFloatType::Float64,
            operator: ComparisonOperator::LessThan,
            arguments,
        } = condition.root().expect("shared comparison").node()
        else {
            panic!("expected Float64 ordering");
        };
        let KernelTermNode::FloatConvert {
            source: ProgramType::Float32,
            destination: ProgramType::Float64,
            operand,
        } = arguments[widened].node()
        else {
            panic!("expected the Float32 operand to widen");
        };
        assert_eq!(
            FloatOperandView::Shared(operand).variable(),
            Some(Variable(10993750))
        );
        assert_eq!(
            FloatOperandView::Shared(&arguments[1 - widened]).variable(),
            Some(Variable(10993751))
        );
    }
}

#[test]
fn float_inequality_lowering_preserves_ieee_constant_results() {
    let _session = VerificationSession::enter();
    for (format, one, two, negative_zero, nan) in [
        (
            KernelFloatType::Float32,
            0x3f800000,
            0x40000000,
            0x80000000,
            0x7fc00123,
        ),
        (
            KernelFloatType::Float64,
            0x3ff0000000000000,
            0x4000000000000000,
            0x8000000000000000,
            0x7ff8000000000123,
        ),
    ] {
        let value = |bits| format.retain(format.literal_from_bits(bits));
        for (left, right, unequal) in [
            (one, one, false),
            (one, two, true),
            (0, negative_zero, false),
            (nan, nan, true),
            (nan, one, true),
            (one, nan, true),
        ] {
            for (operator, expected) in [
                (ComparisonOperator::NotEqual, unequal),
                (ComparisonOperator::Equal, !unequal),
            ] {
                let left_value = value(left);
                let right_value = value(right);
                let left_view = FloatOperandView::from_value(&left_value).unwrap();
                let right_view = FloatOperandView::from_value(&right_value).unwrap();
                assert_eq!(
                    left_view.program_comparison(operator, right_view),
                    Some(KernelTerm::boolean_literal(expected)),
                    "{format:?}: {left:x} {operator:?} {right:x}"
                );
            }
        }
    }
}

#[test]
fn float_call_results_retain_nested_arguments_and_match_native_production() {
    let _session = VerificationSession::enter();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let call = |argument| SpecExpression::PureFunctionApplication {
            name: "float_step".into(),
            arguments: vec![SpecPureFunctionArgument::Value(argument)],
            result_type: format.program_type(),
            pointer_result: None,
            result_object_class: None,
        };
        let expression = call(call(SpecExpression::value(format.retain(
            crate::kernel::KernelTerm::variable(
                crate::kernel::KernelType::Program(format.program_type()),
                Variable(1008203),
            ),
        ))));
        let state = ExecutionState::new();
        let scope = SpecScope::unbound(&state, None);
        let exports = KernelTermExport::float_export_count();
        let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            &expression,
            &PureFactContext::new(),
            &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
        )
        .unwrap();
        let root = paths[0].value.shared().unwrap();
        assert!(matches!(root.node(), KernelTermNode::FloatCall(_)));
        assert!(matches!(
            root.children()[0].node(),
            KernelTermNode::FloatCall(_)
        ));
        assert_eq!(KernelTermExport::float_export_count(), exports);
        let mut execution = ExecutionBudget::new();
        let mut budget = SpecEvaluation::logical(&mut execution);
        budget.machine_result_production_disabled = true;
        let native = evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            &expression,
            &PureFactContext::new(),
            &mut budget,
        )
        .unwrap();
        assert_eq!(
            paths[0].value.clone().into_native(),
            native[0].value.clone().into_native()
        );
    }
}

#[test]
fn float_conditional_handoffs_preserve_exact_equality_and_existing_refusals() {
    let _session = VerificationSession::enter();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let root = KernelTerm::float_call(format, "float_branch".into(), vec![]);
        let left = SpecValue::Shared(root.clone());
        let native = SpecValue::Native(left.clone().into_native());
        let other = SpecValue::Shared(KernelTerm::float_call(
            format,
            "other_branch".into(),
            vec![],
        ));
        let condition =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        let exports = KernelTermExport::float_export_count();
        assert_eq!(
            SpecValue::conditional(&condition, &left, &native, true)
                .unwrap()
                .unwrap()
                .shared(),
            Some(&root)
        );
        assert!(
            SpecValue::conditional(&condition, &left, &other, true)
                .unwrap()
                .is_none()
        );
        assert_eq!(KernelTermExport::float_export_count(), exports);
        assert!(
            SpecValue::conditional(&condition, &left, &other, false)
                .unwrap()
                .is_none()
        );
    }
}

#[test]
fn float_specification_values_and_program_reads_keep_execution_roots() {
    let _session = VerificationSession::enter();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let root = KernelTerm::float_call(format, "float_local".into(), vec![]);
        let mut state = ExecutionState::new();
        state.locals.set_retained_typed_with_all_qualifiers(
            "x",
            SpecValue::Shared(root.clone()),
            format.program_type(),
            false,
            false,
            false,
            false,
        );
        let exports = KernelTermExport::float_export_count();
        let expression = SpecExpression::ProgramExpression(ProgramExpression::Variable("x".into()));
        let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
            SpecScope::unbound(&state, None),
            &expression,
            &PureFactContext::new(),
            &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
        )
        .unwrap();
        assert_eq!(paths[0].value.shared(), Some(&root));
        assert_eq!(KernelTermExport::float_export_count(), exports);
        let expression = SpecExpression::value(format.retain(crate::kernel::KernelTerm::variable(
            crate::kernel::KernelType::Program(format.program_type()),
            Variable(1008300),
        )));
        let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
            SpecScope::unbound(&state, None),
            &expression,
            &PureFactContext::new(),
            &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
        )
        .unwrap();
        assert!(paths[0].value.shared().is_some());
    }
}
