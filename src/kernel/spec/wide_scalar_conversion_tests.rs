use super::*;
#[test]
fn wide_multiply_integer_capture_requires_both_native_product_bounds() {
    let left = crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(150_011));
    let right = crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(150_012));
    let product = IntegerTerm::multiply(
        IntegerTerm::from_machine(
            MachineIntegerType::Int128,
            crate::kernel::MachineOperandView::Old(&program_value_bitvector_term(&left).unwrap()),
        )
        .unwrap(),
        IntegerTerm::from_machine(
            MachineIntegerType::Int128,
            crate::kernel::MachineOperandView::Old(&program_value_bitvector_term(&right).unwrap()),
        )
        .unwrap(),
    );
    let (min, max) = MachineIntegerType::Int128.format().bounds();
    let bounds = [
        crate::kernel::IntegerComparisonOperator::GreaterEqual
            .condition(product.clone(), IntegerTerm::constant(min)),
        crate::kernel::IntegerComparisonOperator::LessEqual
            .condition(product.clone(), IntegerTerm::constant(max)),
    ];
    let native = crate::kernel::program_expression::multiply(
        ProgramExpression::value(left),
        ProgramExpression::value(right),
    );
    let observation = SpecIntegerExpression::FromMachine(Box::new(
        SpecExpression::ProgramExpression(native.clone()),
    ));
    for selected in [vec![], vec![0], vec![1], vec![0, 1]] {
        let mut assumptions = PureFactContext::new();
        for index in &selected {
            assumptions = assumptions.assume_condition_field(bounds[*index].clone(), true);
        }
        let capture =
            capture_spec_integer_value(&ExecutionState::new(), &observation, None, &assumptions);
        assert_eq!(
            capture.is_ok(),
            selected.len() == 2,
            "bounds {selected:?}: {capture:?}"
        );
        if selected.len() == 2 {
            let native_paths = evaluate_spec_expression_paths_with_loop_entry_in(
                &ExecutionState::new(),
                &SpecExpression::ProgramExpression(native.clone()),
                None,
                &assumptions,
                &mut SpecEvaluation::logical(&mut ExecutionBudget::default()),
            )
            .unwrap();
            let specified_paths = evaluate_spec_expression_paths_with_loop_entry_in(
                &ExecutionState::new(),
                &SpecExpression::IntegerToMachine {
                    value: Box::new(SpecIntegerExpression::Term(product.clone().into())),
                    destination: MachineIntegerType::Int128,
                },
                None,
                &assumptions,
                &mut SpecEvaluation::logical(&mut ExecutionBudget::default()),
            )
            .unwrap();
            assert_eq!(native_paths.len(), 1);
            assert_eq!(specified_paths.len(), 1);
            assert_eq!(
                native_paths[0].value.native(),
                specified_paths[0].value.native()
            );
            assert!(native_paths[0].obligations.is_empty());
            assert!(specified_paths[0].obligations.is_empty());
        }
    }
    let overflow = SpecIntegerExpression::FromMachine(Box::new(SpecExpression::ProgramExpression(
        crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::int128_literal(i128::MIN),
            crate::kernel::program_expression::int128_literal(-1),
        ),
    )));
    assert!(
        capture_spec_integer_value(
            &ExecutionState::new(),
            &overflow,
            None,
            &PureFactContext::new()
        )
        .is_err()
    );
}
#[test]
fn wide_scalar_integer_conversion_checks_bounds_and_keeps_symbolic_obligations() {
    for destination in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
        let convert = |integer: IntegerTerm| {
            evaluate_spec_expression_paths_with_loop_entry_in(
                &ExecutionState::new(),
                &SpecExpression::IntegerToMachine {
                    value: Box::new(SpecIntegerExpression::Term(integer.into())),
                    destination,
                },
                None,
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut ExecutionBudget::default()),
            )
        };
        let (min, max) = destination.format().bounds();
        for integer in [min.clone(), max.clone()] {
            let paths = convert(IntegerTerm::constant(integer.clone())).unwrap();
            assert_eq!(paths.len(), 1);
            let root = paths[0]
                .value
                .shared()
                .expect("retained literal conversion");
            let (actual, value) = MachineOperandView::Shared(root)
                .checked_literal_integer_conversion()
                .unwrap();
            assert_eq!(actual, destination);
            assert_eq!(value.to_integer(), integer);
            assert!(paths[0].obligations.is_empty());
        }
        assert!(convert(IntegerTerm::constant(min - 1)).is_err());
        assert!(convert(IntegerTerm::constant(max + 1)).is_err());
        let paths = convert(IntegerTerm::Variable(Variable(148_005))).unwrap();
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].value.program_type(), destination.program_type());
        assert_eq!(paths[0].obligations.len(), 2);
        assert!(paths[0].obligations.iter().any(|obligation| {
            matches!(
                obligation
                    .proposition()
                    .written_integer_comparison()
                    .as_ref(),
                Some((
                    crate::kernel::IntegerComparisonOperator::GreaterEqual,
                    _,
                    true
                ))
            )
        }));
        assert!(paths[0].obligations.iter().any(|obligation| {
            matches!(
                obligation
                    .proposition()
                    .written_integer_comparison()
                    .as_ref(),
                Some((crate::kernel::IntegerComparisonOperator::LessEqual, _, true))
            )
        }));
    }
}
