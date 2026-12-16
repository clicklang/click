use super::*;
use crate::kernel::VerificationSession;

const FORMATS: [MachineIntegerType; 8] = [
    MachineIntegerType::Int8,
    MachineIntegerType::UInt8,
    MachineIntegerType::Int16,
    MachineIntegerType::UInt16,
    MachineIntegerType::Int32,
    MachineIntegerType::UInt32,
    MachineIntegerType::Int64,
    MachineIntegerType::UInt64,
];
const OPS: [MachineBinaryOp; 5] = [
    MachineBinaryOp::Add,
    MachineBinaryOp::Subtract,
    MachineBinaryOp::Multiply,
    MachineBinaryOp::Divide,
    MachineBinaryOp::Remainder,
];

fn native(format: MachineIntegerType, term: KernelTerm) -> ProgramValue {
    value_of(format, term)
}
fn operand(format: MachineIntegerType, value: &KernelTerm, shared: bool) -> SpecValue {
    if shared {
        value.with_machine_observation_type(format).into()
    } else {
        native(format, value.clone()).into()
    }
}

// Materialize only in the oracle: shared observations deliberately keep an
// opaque operand behind a retained cast rather than a boxed native tree.
pub(super) fn native_integer(value: &SharedIntegerTerm) -> IntegerTerm {
    match value.as_ref() {
        IntegerTerm::Machine(m) => {
            let value = native(m.ty(), m.written_producer().clone());
            let (format, word) = value
                .written_integer_operand()
                .expect("native integer operand");
            assert_eq!(format, m.ty());
            IntegerTerm::from_machine(format, word).expect("integer conversion")
        }
        IntegerTerm::Add(a, b) => IntegerTerm::add(native_integer(a), native_integer(b)),
        IntegerTerm::Subtract(a, b) => IntegerTerm::subtract(native_integer(a), native_integer(b)),
        IntegerTerm::Multiply(a, b) => IntegerTerm::multiply(native_integer(a), native_integer(b)),
        value => value.clone(),
    }
}
pub(super) fn native_domain(value: &Proposition) -> Proposition {
    match value {
        Proposition::And(a, b) => {
            Proposition::And(Box::new(native_domain(a)), Box::new(native_domain(b)))
        }
        Proposition::Or(a, b) => {
            Proposition::Or(Box::new(native_domain(a)), Box::new(native_domain(b)))
        }
        Proposition::ConditionIs(..) => match value.written_integer_comparison() {
            Some((
                op @ (crate::kernel::IntegerComparisonOperator::LessEqual
                | crate::kernel::IntegerComparisonOperator::GreaterEqual),
                [a, b],
                truth,
            )) => Proposition::condition_is(
                op.condition(native_integer(&a), native_integer(&b)),
                truth,
            ),
            _ => boxed_domain(value),
        },
        _ => value.clone(),
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn mixed_arithmetic_matches_native_terms_and_domains() {
    let _session = VerificationSession::enter();
    for a in FORMATS {
        for b in FORMATS {
            for op in OPS {
                for defined in [false, true] {
                    let mut execution = ExecutionBudget::new();
                    let mut budget = SpecEvaluation::logical(&mut execution);
                    budget.program_definedness = defined;
                    for case in 0..4 {
                        let term = |format: MachineIntegerType, id| match case {
                            0 => roots::int32_var(Variable(id)),
                            1 => opaque(format, "mixed_operand", Variable(id)),
                            2 => constant_word(format, &0.into()).unwrap(),
                            _ => {
                                let high = num_bigint::BigInt::from(1u8)
                                    << (format.format().bits()
                                        - u32::from(format.format().is_signed()))
                                        as usize;
                                let n = if format.format().is_signed() {
                                    -high
                                } else {
                                    high - 1u8
                                };
                                constant_word(format, &n).unwrap()
                            }
                        };
                        let left = term(a, 995450);
                        let right = term(b, 995451);
                        let mut expected = crate::kernel::eval::apply_spec_machine_arithmetic(
                            op,
                            if defined {
                                SpecDivision::CDefined
                            } else {
                                SpecDivision::Total
                            },
                            &native(a, left.clone()),
                            &native(b, right.clone()),
                            &ExecutionFacts::default(),
                            &[],
                        )
                        .unwrap();
                        for o in &mut expected.obligations {
                            o.proposition = native_domain(o.proposition());
                        }
                        let ExpressionOutcome::Value(expected_value) = expected.outcome else {
                            panic!()
                        };
                        for (l_shared, r_shared) in
                            [(false, false), (true, false), (false, true), (true, true)]
                        {
                            let l = operand(a, &left, l_shared);
                            let r = operand(b, &right, r_shared);
                            let exports = KernelTermExport::machine_export_count();
                            let result = apply_values(Some(op), &l, &r, &budget).unwrap();
                            assert_eq!(KernelTermExport::machine_export_count(), exports);
                            assert_eq!(
                                SpecValue::Shared(result.value).into_native(),
                                expected_value,
                                "{a:?}/{b:?} {op:?} case={case}"
                            );
                            let obligations: Vec<_> = result
                                .obligations
                                .into_iter()
                                .map(|mut o| {
                                    o.proposition = native_domain(o.proposition());
                                    o
                                })
                                .collect();
                            assert_eq!(
                                obligations, expected.obligations,
                                "domain: {a:?}/{b:?} {op:?} case={case} defined={defined}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn mixed_arithmetic_evaluator_preserves_nested_results_and_refusals() {
    for (a, b) in [
        (MachineIntegerType::Int8, MachineIntegerType::UInt16),
        (MachineIntegerType::UInt32, MachineIntegerType::Int64),
        (MachineIntegerType::Int32, MachineIntegerType::UInt64),
    ] {
        let leaf = |format, id| {
            Box::new(SpecExpression::value(native(
                format,
                roots::int32_var(Variable(id)),
            )))
        };
        let expression = SpecExpression::Add(
            Box::new(SpecExpression::Multiply(leaf(a, 995452), leaf(b, 995453))),
            leaf(a, 995454),
        );
        let normalize = |mut paths: Vec<SpecExpressionPath>| {
            for p in &mut paths {
                for o in &mut p.obligations {
                    o.proposition = native_domain(o.proposition());
                }
            }
            paths
        };
        assert_eq!(
            normalize(evaluate(&expression, false)),
            normalize(evaluate(&expression, true))
        );
    }
    let mut execution = ExecutionBudget::new();
    let budget = SpecEvaluation::logical(&mut execution);
    let left = SpecValue::Native(crate::kernel::test_terms::int32_variable_value(995455));
    let right = SpecValue::Native(crate::kernel::test_terms::uint64_variable_value(995456));
    assert!(apply_values(Some(MachineBinaryOp::ShiftLeft), &left, &right, &budget).is_some());
    let wide = SpecValue::Native(
        crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(995457)),
    );
    assert!(apply_values(Some(MachineBinaryOp::Add), &wide, &right, &budget).is_none());
}

mod scaling_tests {
    include!("../../../scaling_tests/kernel/spec/shared_machine_mixed_width.rs");
}

#[test]
fn mixed_literal_arithmetic_preserves_operand_spellings_and_signed_refusals() {
    use MachineBinaryOp::{Add, Divide, Multiply, Remainder, Subtract};
    use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
    let _session = VerificationSession::enter();
    let word = KernelTerm::machine_word;
    let raw = |ty, op, a, b| KernelTerm::machine_binary_shared(ty, op, [a, b]);
    let run = |ty, op, a, b, expected| {
        let exports = KernelTermExport::machine_export_count();
        let result = logical_binary(ty, op, a, b);
        assert_eq!(result, expected, "{ty:?} {op:?}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    };
    let seven = word(Int64, 7);
    let unsigned = word(UInt64, 7);
    let high = 1u128 << 63;
    let mask = u128::from(u64::MAX);
    // A wide operand in word32 arithmetic is not a word32 literal.
    run(
        Int32,
        Subtract,
        seven.clone(),
        seven.clone(),
        word(Int32, 0),
    );
    run(
        Int32,
        Add,
        seven.clone(),
        word(Int64, 0),
        raw(Int32, Add, seven.clone(), word(Int64, 0)),
    );
    for (op, n) in [(Add, 0), (Subtract, 0), (Multiply, 1), (Divide, 1)] {
        run(
            UInt32,
            op,
            unsigned.clone(),
            word(Int32, n),
            unsigned.with_machine_observation_type(UInt32),
        );
    }
    run(
        UInt32,
        Multiply,
        unsigned.clone(),
        word(Int32, 0),
        word(UInt32, 0),
    );
    run(
        UInt32,
        Divide,
        unsigned.clone(),
        word(Int32, 0),
        raw(UInt32, Divide, unsigned.clone(), word(UInt32, 0)),
    );

    // A signed wide operation reads both wide spellings as signed bits.
    // Overflow and division by zero keep both signed literal operands.
    for (left, right) in [(UInt64, Int64), (Int64, UInt64)] {
        for (op, a, b, answer) in [
            (Add, 0, 7, Some(7)),
            (Subtract, 7, 7, Some(0)),
            (Multiply, 7, 0, Some(0)),
            (Divide, mask, 2, Some(0)),
            (Remainder, mask, 2, Some(mask)),
            (Add, high - 1, 2, None),
            (Subtract, high, 1, None),
            (Multiply, high - 1, 2, None),
            (Divide, high, mask, None),
            (Remainder, high, mask, None),
            (Divide, 7, 0, None),
        ] {
            let expected = answer
                .map(|bits| word(Int64, bits))
                .unwrap_or_else(|| raw(Int64, op, word(Int64, a), word(Int64, b)));
            run(Int64, op, word(left, a), word(right, b), expected);
        }
    }
    let narrow = word(UInt32, 7);
    run(
        Int64,
        Multiply,
        word(UInt64, 1),
        narrow.clone(),
        narrow.with_machine_observation_type(Int64),
    );
    run(
        Int64,
        Add,
        unsigned.clone(),
        narrow.clone(),
        raw(
            Int64,
            Add,
            unsigned.with_machine_observation_type(Int64),
            narrow,
        ),
    );
    for (op, n) in [(Add, 0), (Subtract, 0), (Multiply, 1)] {
        run(
            UInt64,
            op,
            seven.clone(),
            word(UInt64, n),
            seven.with_machine_observation_type(UInt64),
        );
    }
    run(
        UInt64,
        Multiply,
        seven.clone(),
        word(UInt64, 0),
        word(UInt64, 0),
    );
    run(
        UInt64,
        Divide,
        seven.clone(),
        word(UInt64, 1),
        raw(
            UInt64,
            Divide,
            seven.with_machine_observation_type(UInt64),
            word(UInt64, 1),
        ),
    );
}
