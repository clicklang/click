use super::mixed_width_tests::native_integer;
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
const OPS: [MachineBinaryOp; 2] = [MachineBinaryOp::ShiftLeft, MachineBinaryOp::ShiftRight];
fn input(format: MachineIntegerType, value: &KernelTerm, shared: bool) -> SpecValue {
    if shared {
        value.with_machine_observation_type(format).into()
    } else {
        value_of(format, value.clone()).into()
    }
}

// Compare the guards as mathematical relations, folding polarity and native
// machine comparisons while materializing operands only in this oracle.
fn native_domain(value: &Proposition) -> Proposition {
    use crate::kernel::IntegerComparisonOperator as Op;
    match value {
        Proposition::And(a, b) => {
            Proposition::And(Box::new(native_domain(a)), Box::new(native_domain(b)))
        }
        Proposition::ConditionIs(condition, truth)
            if condition.producer_view().comparison().is_some() =>
        {
            let lifted = crate::kernel::machine_integer::comparison::comparison_field_view(
                condition.producer_view(),
                *truth,
            )
            .unwrap()
            .integer_proposition();
            native_domain(&lifted)
        }
        comparison if let Some((op, [a, b], truth)) = comparison.written_integer_comparison() => {
            let (a, b, less) = match op {
                Op::LessThan => (a, b, true),
                Op::GreaterThan => (b, a, true),
                Op::LessEqual => (a, b, false),
                Op::GreaterEqual => (b, a, false),
                _ => return value.clone(),
            };
            let negated = !truth;
            let (a, b) = (native_integer(&a), native_integer(&b));
            let (a, b, less) = if negated { (b, a, !less) } else { (a, b, less) };
            Proposition::condition_is(
                if less {
                    crate::kernel::IntegerComparisonOperator::LessThan.condition(a, b)
                } else {
                    crate::kernel::IntegerComparisonOperator::LessEqual.condition(a, b)
                },
                true,
            )
        }
        _ => value.clone(),
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.5s in the parallel gate"]
fn program_shifts_match_native_terms_and_independently_typed_count_domains() {
    check_shift_parity(false);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.5s in the parallel gate"]
fn rust_shifts_match_native_terms_and_original_width_count_domains() {
    check_shift_parity(true);
}

fn check_shift_parity(rust: bool) {
    let _session = VerificationSession::enter();
    let mut execution = ExecutionBudget::new();
    let budget = SpecEvaluation::logical(&mut execution);
    for a in FORMATS {
        for b in FORMATS {
            let mut counts = vec![
                roots::int32_var(Variable(995471)),
                opaque(b, "shift_count", Variable(995472)),
            ];
            for n in [-1i64, 0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 1 << 32] {
                if let Some(word) = constant_word(b, &n.into()) {
                    counts.push(word);
                }
            }
            let (low, high) = a.format().bounds();
            let mut operands = vec![
                roots::int32_var(Variable(995473)),
                opaque(a, "shift_value", Variable(995474)),
            ];
            for n in [low, high, 0.into(), 1.into()] {
                operands.push(constant_word(a, &n).unwrap());
            }
            for op in OPS {
                for left in &operands {
                    for right in &counts {
                        let mut expected = if rust {
                            crate::kernel::eval::apply_spec_rust_shift(
                                op,
                                &value_of(a, left.clone()),
                                &value_of(b, right.clone()),
                                &ExecutionFacts::default(),
                                &[],
                            )
                        } else {
                            crate::kernel::eval::apply_spec_machine_arithmetic(
                                op,
                                SpecDivision::Total,
                                &value_of(a, left.clone()),
                                &value_of(b, right.clone()),
                                &ExecutionFacts::default(),
                                &[],
                            )
                        }
                        .unwrap();
                        for o in &mut expected.obligations {
                            o.proposition = native_domain(o.proposition());
                        }
                        let ExpressionOutcome::Value(expected_value) = expected.outcome else {
                            panic!()
                        };
                        for (l, r) in [(false, false), (true, false), (false, true), (true, true)] {
                            let left = input(a, left, l);
                            let right = input(b, right, r);
                            let exports = KernelTermExport::machine_export_count();
                            let mut result = if rust {
                                shifts::rust(op, &left, &right)
                            } else {
                                apply_values(Some(op), &left, &right, &budget)
                            }
                            .unwrap();
                            assert_eq!(KernelTermExport::machine_export_count(), exports);
                            let expected_word =
                                crate::kernel::spec::program_value_bitvector_term(&expected_value)
                                    .expect("written shift result");
                            let result_format = MachineIntegerType::from_program_type(
                                expected_value.program_type(),
                            )
                            .unwrap();
                            if let Some(imported) = KernelTermImport::default()
                                .machine_arithmetic(result_format, &expected_word)
                            {
                                assert_eq!(
                                    result.value, imported,
                                    "native shared identity {a:?}/{b:?} {op:?} for {expected_word:?}"
                                );
                            }
                            assert_eq!(
                                SpecValue::Shared(result.value).into_native(),
                                expected_value,
                                "{a:?}/{b:?} {op:?}"
                            );
                            for o in &mut result.obligations {
                                o.proposition = native_domain(o.proposition());
                            }
                            assert_eq!(
                                result.obligations, expected.obligations,
                                "domain {a:?}/{b:?} {op:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn program_shift_evaluator_retains_wide_count_refusals() {
    for op in OPS {
        let left = Box::new(SpecExpression::value(
            crate::kernel::test_terms::int32_variable_value(995475),
        ));
        let right = Box::new(SpecExpression::value(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::literal(1 << 32),
        )));
        let expression = if op == MachineBinaryOp::ShiftLeft {
            SpecExpression::ShiftLeft(left, right)
        } else {
            SpecExpression::ShiftRight(left, right)
        };
        let normalize = |mut paths: Vec<SpecExpressionPath>| {
            for path in &mut paths {
                for o in &mut path.obligations {
                    o.proposition = native_domain(o.proposition());
                }
            }
            paths
        };
        assert_eq!(
            normalize(evaluate(&expression, false)),
            normalize(evaluate(&expression, true))
        );
        let mut execution = ExecutionBudget::new();
        let budget = SpecEvaluation::logical(&mut execution);
        let result = apply_values(
            Some(op),
            &crate::kernel::test_terms::int32_literal_value(1).into(),
            &ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(1 << 32)).into(),
            &budget,
        )
        .unwrap();
        assert!(
            result
                .obligations
                .iter()
                .any(|o| !PureFactContext::new().proves_exact(o.proposition()))
        );
    }
}

#[test]
fn rust_shift_evaluator_retains_narrow_result_and_count_refusals() {
    for format in FORMATS {
        for op in OPS {
            let leaf = SpecExpression::value(value_of(format, roots::int32_var(Variable(995490))));
            let count = || {
                Box::new(SpecExpression::value(ProgramValue::UInt64(
                    crate::kernel::RetainedUInt64::literal(1),
                )))
            };
            let shift = |value| {
                if op == MachineBinaryOp::ShiftLeft {
                    SpecExpression::RustShiftLeft(Box::new(value), count())
                } else {
                    SpecExpression::RustShiftRight(Box::new(value), count())
                }
            };
            let expression = shift(shift(leaf));
            let _session = VerificationSession::enter();
            let mut execution = ExecutionBudget::new();
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope::unbound(&ExecutionState::new(), None),
                &expression,
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut execution),
            )
            .unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(paths.len(), 1);
            assert!(matches!(paths[0].value, SpecValue::Shared(_)));
            assert_eq!(paths[0].value.program_type(), format.program_type());
            assert_eq!(native_results(paths), evaluate(&expression, true));
            let value = value_of(format, roots::int32_var(Variable(995491))).into();
            let count = ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(u64::from(
                format.format().bits(),
            )))
            .into();
            let result = shifts::rust(op, &value, &count).unwrap();
            assert!(
                result
                    .obligations
                    .iter()
                    .any(|o| !PureFactContext::new().proves_exact(o.proposition()))
            );
        }
    }
    let wide = crate::kernel::MachineIntegerType::Int128
        .symbolic_value(Variable(995492))
        .into();
    let word = crate::kernel::test_terms::int32_literal_value(1).into();
    assert!(shifts::rust(MachineBinaryOp::ShiftLeft, &wide, &word).is_none());
    assert!(shifts::rust(MachineBinaryOp::ShiftLeft, &word, &wide).is_none());
}

/// A narrow left shift by a 32-bit count is one term however it is written:
/// the Surface Rust shift and the Rust frontend's program shift (decision G4)
/// both build the narrow type's native shift, and the Surface form keeps its
/// count-range obligation.
#[test]
fn a_narrow_rust_left_shift_is_the_native_shift_the_frontend_builds() {
    let _session = VerificationSession::enter();
    for format in [
        MachineIntegerType::UInt8,
        MachineIntegerType::Int8,
        MachineIntegerType::UInt16,
        MachineIntegerType::Int16,
    ] {
        for count_format in [MachineIntegerType::UInt32, MachineIntegerType::Int32] {
            let value = input(format, &roots::int32_var(Variable(995495)), true);
            let count = input(count_format, &roots::int32_var(Variable(995496)), true);
            let surface = shifts::rust(MachineBinaryOp::ShiftLeft, &value, &count).unwrap();
            let program =
                narrow::execution_shift_left(format, &value, &count).expect("native narrow shift");
            assert_eq!(surface.value, program, "{format:?} << {count_format:?}");
            assert!(
                surface
                    .obligations
                    .iter()
                    .any(|o| !PureFactContext::new().proves_exact(o.proposition())),
                "{format:?} << {count_format:?} keeps its count obligation"
            );
        }
    }
}

mod scaling_tests {
    include!("../../../scaling_tests/kernel/spec/shared_machine_shifts.rs");
}

#[test]
fn literal_operations_keep_signed_refusals_and_independent_count_widths() {
    use MachineBinaryOp::*;
    use MachineIntegerType::*;
    let _session = VerificationSession::enter();
    for format in [Int32, UInt32, Int64, UInt64] {
        let width = u128::from(format.format().bits());
        let high = 1u128 << (width - 1);
        let mask = format.format().mask();
        let signed = matches!(format, Int32 | Int64);
        let literal = |bits| KernelTerm::machine_word(format, bits);
        let exports = KernelTermExport::machine_export_count();
        // The signed 64-bit arithmetic operators keep an overflowing
        // application. The other word carriers compute the wrapped bits.
        for (op, a, b, answer) in [
            (Add, high - 1, 2, (format != Int64).then_some(high + 1)),
            (Subtract, high, 1, (format != Int64).then_some(high - 1)),
            (Multiply, high - 1, 2, (format != Int64).then_some(mask - 1)),
            (Divide, high, mask, (!signed).then_some(0)),
            (Remainder, high, mask, (!signed).then_some(high)),
            (Divide, 7, 0, None),
            (Remainder, 7, 0, None),
            (Divide, 7, 2, Some(3)),
            (Remainder, 7, 2, Some(1)),
        ] {
            let result = logical_binary(format, op, literal(a), literal(b));
            let expected = answer.map(literal).unwrap_or_else(|| {
                KernelTerm::machine_binary_shared(format, op, [literal(a), literal(b)])
            });
            assert_eq!(result, expected, "{format:?} {a} {op:?} {b}");
        }
        for count_format in [format, if width == 64 { UInt32 } else { UInt64 }] {
            for (op, bits, count, answer) in [
                (ShiftLeft, high, 1, (!signed).then_some(0)),
                (ShiftLeft, high - 1, 2, (!signed).then_some(mask - 3)),
                (
                    ShiftRight,
                    high,
                    1,
                    Some(if signed { high + high / 2 } else { high / 2 }),
                ),
                (ShiftLeft, 7, 0, Some(7)),
                (ShiftRight, 7, 0, Some(7)),
                (ShiftLeft, 3, width, None),
                (ShiftRight, 3, width, None),
            ] {
                let right = KernelTerm::machine_word(count_format, count);
                let result = logical_binary(format, op, literal(bits), right.clone());
                // A word32 operator does not read a word64 literal as a word32 count.
                let expected = answer
                    .filter(|_| width == 64 || count_format == format)
                    .map(literal)
                    .unwrap_or_else(|| {
                        KernelTerm::machine_binary_shared(format, op, [literal(bits), right])
                    });
                assert_eq!(
                    result, expected,
                    "{format:?} {bits} {op:?} {count} at {count_format:?}"
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn shifts_keep_the_literal_count_root_when_its_width_has_no_word_evaluation() {
    use MachineIntegerType::*;
    let _session = VerificationSession::enter();
    for format in [Int32, UInt32, Int64, UInt64] {
        let left = KernelTerm::machine_word(format, 7);
        for count_format in [Int8, UInt16, UInt128] {
            for bits in [1, count_format.format().mask()] {
                let count = KernelTerm::machine_word(count_format, bits);
                for operator in [MachineBinaryOp::ShiftLeft, MachineBinaryOp::ShiftRight] {
                    let exports = KernelTermExport::machine_export_count();
                    let result = logical_binary(format, operator, left.clone(), count.clone());
                    let KernelTermNode::MachineBinary { arguments, .. } = result.node() else {
                        panic!("shift with {count_format:?} count");
                    };
                    assert_eq!(arguments[1], count);
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }
}

#[test]
fn signed_shift_discarding_high_bits_preserves_the_unfolded_operation() {
    use MachineIntegerType::{Int64, UInt32};
    let _session = VerificationSession::enter();
    let left_literal = || KernelTerm::machine_word(Int64, 1 << 62);
    let count_literal = || KernelTerm::machine_word(UInt32, 2);
    let result = logical_binary(
        Int64,
        MachineBinaryOp::ShiftLeft,
        left_literal(),
        count_literal(),
    );
    assert!(matches!(
        result.node(),
        KernelTermNode::MachineBinary { .. }
    ));
    assert_eq!(MachineOperandView::Shared(&result).int64_constant(), None);
    // The written constructor kept this overflowing literal shift as its
    // operator node, as the logical one does.
    assert_eq!(
        result,
        KernelTerm::machine_binary_folded(
            Int64,
            MachineBinaryOp::ShiftLeft,
            [
                MachineOperandView::Shared(&left_literal()),
                MachineOperandView::Shared(&count_literal())
            ],
        )
    );
}

#[test]
fn shifts_admit_the_signed_word_reading_and_preserve_independent_operand_spellings() {
    use MachineIntegerType::*;
    let _session = VerificationSession::enter();
    for (format, left_format, count_format) in [
        (Int64, UInt64, UInt32),
        (Int64, UInt64, Int64),
        (UInt64, Int64, UInt32),
        (Int32, Int64, Int32),
        (UInt32, UInt64, UInt32),
    ] {
        for (bits, count) in [
            (7, 0),
            (7, 2),
            (i64::MAX as u128, 1),
            (1_u128 << 63, 2),
            (7, 64),
        ] {
            let left = KernelTerm::machine_word(left_format, bits);
            let right = KernelTerm::machine_word(count_format, count);
            for operator in [MachineBinaryOp::ShiftLeft, MachineBinaryOp::ShiftRight] {
                let exports = KernelTermExport::machine_export_count();
                let result = logical_binary(format, operator, left.clone(), right.clone());
                let operand = left.with_machine_observation_type(format);
                let expected = if format == Int64 && count < 64 {
                    let signed = bits as i64;
                    let folded = match operator {
                        MachineBinaryOp::ShiftRight => Some(signed >> count),
                        MachineBinaryOp::ShiftLeft if signed >= 0 => {
                            i64::try_from(i128::from(signed) << count).ok()
                        }
                        _ => None,
                    };
                    folded
                        .map(|v| KernelTerm::machine_word(Int64, u128::from(v as u64)))
                        .unwrap_or_else(|| {
                            let input = if signed >= 0 {
                                KernelTerm::machine_word(Int64, bits)
                            } else {
                                operand
                            };
                            KernelTerm::machine_binary_shared(
                                format,
                                operator,
                                [input, right.clone()],
                            )
                        })
                } else if matches!(format, Int32 | UInt32) {
                    if count == 0 && (format == UInt32 || operator == MachineBinaryOp::ShiftRight) {
                        operand
                    } else {
                        // An unevaluated word32 shift keeps the wide producer as written.
                        KernelTerm::machine_binary_shared(
                            format,
                            operator,
                            [left.clone(), right.clone()],
                        )
                    }
                } else {
                    KernelTerm::machine_binary_shared(format, operator, [operand, right.clone()])
                };
                assert_eq!(
                    result, expected,
                    "{format:?} {left_format:?} {bits:#x} {operator:?} {count_format:?} {count}"
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                if let KernelTermNode::MachineBinary { arguments, .. } = result.node() {
                    assert_eq!(arguments[1].ty(), right.ty());
                }
            }
        }
    }
}
