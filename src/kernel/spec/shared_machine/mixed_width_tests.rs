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

fn native(format: MachineIntegerType, term: OldMachineTerm) -> ProgramValue {
    match format {
        MachineIntegerType::Int8 => {
            ProgramValue::Int8(crate::kernel::RetainedInt8::from_written_word(term))
        }
        MachineIntegerType::UInt8 => {
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(term))
        }
        MachineIntegerType::Int16 => {
            ProgramValue::Int16(crate::kernel::RetainedInt16::from_written_word(term))
        }
        MachineIntegerType::UInt16 => {
            ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_written_word(term))
        }
        _ => wrap(format, term),
    }
}
fn operand(format: MachineIntegerType, value: &OldMachineTerm, shared: bool) -> SpecValue {
    if shared {
        KernelTerm::retained_machine_operand(format, MachineOperandView::Old(value)).into()
    } else {
        native(format, value.clone()).into()
    }
}

// Materialize only in the oracle: shared observations deliberately keep an
// opaque operand behind a retained cast rather than a boxed native tree.
pub(super) fn native_integer(value: &SharedIntegerTerm) -> IntegerTerm {
    match value.as_ref() {
        IntegerTerm::Machine(m) => IntegerTerm::from_machine(m.ty(), m.value().clone()).unwrap(),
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
                            0 => OldMachineTerm::var(Variable(id)),
                            1 => OldMachineTerm::opaque_conversion(
                                "mixed_operand",
                                OldMachineTerm::var(Variable(id)),
                            ),
                            2 => crate::kernel::machine_integer::range::constant_word(
                                format,
                                &0.into(),
                            )
                            .unwrap(),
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
                                crate::kernel::machine_integer::range::constant_word(format, &n)
                                    .unwrap()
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
                OldMachineTerm::var(Variable(id)),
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
    let left = SpecValue::Native(crate::kernel::int32(OldMachineTerm::var(Variable(995455))));
    let right = SpecValue::Native(ProgramValue::UInt64(
        crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::var(Variable(995456))),
    ));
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
fn mixed_literal_arithmetic_preserves_native_identities_and_signed_refusals() {
    use MachineBinaryOp::{Add, Divide, Multiply, Remainder, Subtract};
    use MachineIntegerType::{Int32, Int64, UInt32, UInt64};

    let _session = VerificationSession::enter();
    for (format, left_format, right_format) in [
        (Int32, Int64, Int64),
        (UInt32, UInt64, Int32),
        (Int64, UInt64, UInt32),
        (Int64, UInt64, Int64),
        (Int64, Int64, UInt64),
        (UInt64, Int64, UInt64),
    ] {
        for (a, b) in [
            (0, 7),
            (7, 0),
            (1, 7),
            (7, 1),
            (7, 7),
            (i64::MAX as u128, 2),
            (1_u128 << 63, u64::MAX.into()),
        ] {
            let left = KernelTerm::machine_word(left_format, a);
            let right = KernelTerm::machine_word(right_format, b);
            for op in [Add, Subtract, Multiply, Divide, Remainder] {
                let expected = OldMachineTerm::logical_machine_binary(
                    format,
                    op,
                    left.machine_literal().unwrap().old_term(),
                    right.machine_literal().unwrap().old_term(),
                );
                let exports = KernelTermExport::machine_export_count();
                let result = logical_binary(format, op, left.clone(), right.clone());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(
                    KernelTermExport::machine(&result).unwrap(),
                    expected,
                    "{format:?} {left_format:?} {a} {op:?} {right_format:?} {b}"
                );
            }
        }
    }
}
