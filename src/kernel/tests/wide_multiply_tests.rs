use super::*;
use crate::kernel::test_terms::*;
use num_bigint::BigInt;

fn evaluated(expression: ProgramExpression) -> ExpressionOutcome {
    let theorem = prove_program_expression_evaluation(ExecutionState::new(), expression).unwrap();
    let Proposition::ProgramExpressionEvaluates { outcome, .. } = theorem.proposition() else {
        unreachable!()
    };
    let native_outcome = outcome.old_form();
    let outcome = &native_outcome;
    outcome.clone().map_value(Into::into)
}

fn product_and_bounds(
    left: MachineIntegerType,
    right: MachineIntegerType,
) -> (IntegerTerm, [StoredConditionTerm; 2]) {
    let product = IntegerTerm::multiply(
        IntegerTerm::from_machine(
            left,
            crate::kernel::MachineOperandView::Old(&old_word(&int32_var(Variable(150_001)))),
        )
        .unwrap(),
        IntegerTerm::from_machine(
            right,
            crate::kernel::MachineOperandView::Old(&old_word(&int32_var(Variable(150_002)))),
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
    (product, bounds)
}

#[test]
fn wide_multiply_constants_match_exact_oracle_at_signed_boundaries() {
    let samples = [
        i128::MIN,
        i128::MIN + 1,
        -((1i128 << 100) + 1),
        -(1i128 << 64),
        i128::from(i64::MIN),
        -2,
        -1,
        0,
        1,
        2,
        i128::from(u64::MAX),
        1i128 << 100,
        i128::MAX - 1,
        i128::MAX,
    ];
    let (min, max) = MachineIntegerType::Int128.format().bounds();
    for left in samples {
        for right in samples {
            let product = BigInt::from(left) * BigInt::from(right);
            let outcome = evaluated(crate::kernel::program_expression::multiply(
                crate::kernel::program_expression::int128_literal(left),
                crate::kernel::program_expression::int128_literal(right),
            ));
            if product < min || product > max {
                assert_eq!(
                    outcome,
                    ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::SignedOverflow),
                    "{left} * {right}"
                );
            } else {
                let ExpressionOutcome::Value(value) = outcome else {
                    panic!("{left} * {right}: {outcome:?}")
                };
                assert_eq!(value.program_type(), ProgramType::Int128);
                assert_eq!(
                    MachineIntegerType::Int128
                        .constant_from_value(&value)
                        .unwrap()
                        .to_integer(),
                    product
                );
            }
        }
    }
}

#[test]
fn wide_multiply_promotes_narrow_operands_before_multiplying() {
    for (left, right, expected) in [
        (
            crate::kernel::program_expression::int128_literal(2),
            crate::kernel::program_expression::uint64_literal(u64::MAX),
            BigInt::from(u64::MAX) * 2,
        ),
        (
            crate::kernel::program_expression::cast(
                crate::kernel::program_expression::int64_literal(i64::MIN),
                ProgramType::Int128,
            ),
            crate::kernel::program_expression::int32_literal(i32::MIN as u32),
            BigInt::from(i64::MIN) * BigInt::from(i32::MIN),
        ),
        (
            crate::kernel::program_expression::int32_literal((-1i32) as u32),
            crate::kernel::program_expression::int128_literal(i128::MIN + 1),
            -BigInt::from(i128::MIN + 1),
        ),
        (
            ProgramExpression::value(ProgramValue::bool_constant(true)),
            crate::kernel::program_expression::int128_literal(i128::MIN),
            BigInt::from(i128::MIN),
        ),
    ] {
        let ExpressionOutcome::Value(value) =
            evaluated(crate::kernel::program_expression::multiply(left, right))
        else {
            panic!("valid wide product")
        };
        assert_eq!(
            MachineIntegerType::Int128
                .constant_from_value(&value)
                .unwrap()
                .to_integer(),
            expected
        );
    }
    // Casting the result cannot rescue overflow that occurred at the source width.
    assert_eq!(
        evaluated(crate::kernel::program_expression::cast(
            crate::kernel::program_expression::multiply(
                crate::kernel::program_expression::int64_literal(i64::MAX),
                crate::kernel::program_expression::int32_literal(2)
            ),
            ProgramType::Int128
        )),
        ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::SignedOverflow)
    );
    assert_eq!(
        evaluated(crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::int128_literal(0),
            crate::kernel::program_expression::divide(
                crate::kernel::program_expression::int64_literal(1),
                crate::kernel::program_expression::int64_literal(0)
            )
        )),
        ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::DivisionByZero)
    );
}

#[test]
fn wide_multiply_unknown_bounds_retain_normal_and_both_overflow_paths() {
    let (_, bounds) = product_and_bounds(MachineIntegerType::Int128, MachineIntegerType::Int128);
    for provided in 0..=2 {
        let mut assumptions = PureFactContext::new();
        for bound in &bounds[..provided] {
            assumptions = assumptions.assume_condition_field(bound.clone(), true);
        }
        let paths = crate::kernel::eval::apply_program_multiply(
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(150_001)),
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(150_002)),
            Vec::new().into(),
            Vec::new(),
            &assumptions,
        );
        assert_eq!(paths.len(), 3 - provided);
        let normals: Vec<_> = paths
            .iter()
            .filter(|path| matches!(path.outcome, ExpressionOutcome::Value(_)))
            .collect();
        assert_eq!(normals.len(), 1);
        let normal = normals[0];
        let ExpressionOutcome::Value(value) = &normal.outcome else {
            unreachable!()
        };
        let (format, operand) = value.written_integer_operand().expect("typed wide result");
        assert_eq!(format, MachineIntegerType::Int128);
        let observed = operand.observe(format).unwrap();
        let (product, _) =
            product_and_bounds(MachineIntegerType::Int128, MachineIntegerType::Int128);
        let definition = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.condition(observed, product),
            true,
        );
        assert!(
            normal
                .facts
                .iter()
                .any(|fact| fact.proposition() == &definition)
        );
        assert!(
            paths
                .iter()
                .filter(|path| matches!(path.outcome, ExpressionOutcome::UndefinedBehavior(_)))
                .all(|path| path
                    .facts
                    .iter()
                    .all(|fact| fact.proposition() != &definition))
        );
        for bound in &bounds[provided..] {
            assert!(
                normal
                    .facts
                    .iter()
                    .any(|fact| fact.proposition()
                        == &Proposition::condition_is(bound.clone(), true))
            );
        }
        assert!(
            paths
                .iter()
                .filter(|path| matches!(
                    path.outcome,
                    ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::SignedOverflow)
                ))
                .count()
                == 2 - provided
        );
    }
    let expression = crate::kernel::program_expression::multiply(
        ProgramExpression::value(
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(150_001)),
        ),
        ProgramExpression::value(
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(150_002)),
        ),
    );
    assert!(prove_program_expression_evaluation(ExecutionState::new(), expression).is_none());
}

#[test]
fn wide_multiply_unsupported_unsigned_and_noninteger_operands_stay_refused() {
    for expression in [
        crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::int128_literal(1),
            crate::kernel::program_expression::uint128_literal(1),
        ),
        crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::uint128_literal(1),
            crate::kernel::program_expression::int128_literal(1),
        ),
        crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::uint128_literal(1),
            crate::kernel::program_expression::uint128_literal(1),
        ),
        crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::int128_literal(1),
            crate::kernel::program_expression::float64_literal(0),
        ),
        crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::int128_literal(1),
            program_void_value(),
        ),
    ] {
        assert_eq!(
            evaluated(expression),
            ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
        );
    }
}

#[test]
fn wide_multiply_calls_keep_wide_result_and_caller_storage() {
    let function = program_function(
        ProgramType::Int128,
        "wide_product",
        vec![
            program_parameter("left", ProgramType::Int128),
            program_parameter("right", ProgramType::Int128),
        ],
        program_return(crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::variable("left"),
            crate::kernel::program_expression::variable("right"),
        )),
    );
    let state = ExecutionState::new().with_local("caller", int32_value(77));
    let theorem = prove_symbolic_program_function_execution(
        state.clone(),
        function,
        vec![
            crate::kernel::program_expression::int64_literal(i64::MIN),
            crate::kernel::program_expression::int32_literal(i32::MIN as u32),
        ],
        PureFactContext::new(),
    )
    .unwrap();
    let Proposition::ProgramFunctionVerifies {
        outcome: FunctionOutcome::Return {
            state: returned,
            value,
        },
        ..
    } = theorem.proposition()
    else {
        panic!("{:?}", theorem.proposition())
    };
    assert_eq!(**returned, state);
    assert_eq!(
        MachineIntegerType::Int128
            .constant_from_value(&value.native())
            .unwrap()
            .to_integer(),
        BigInt::from(i64::MIN) * BigInt::from(i32::MIN)
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/tests/wide_multiply_tests.rs");
}
