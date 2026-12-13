//! Logical operators construct one value and retain mandatory domain debts.
//! No ambient facts participate in selecting the term or its domain.
use super::*;
use crate::kernel::MachineBinaryOp;

mod wide;

/// Whether a quotient or remainder owes C's nonzero divisor.
///
/// Specification `/` and `%` are total: a zero divisor leaves the kernel's
/// opaque quotient term, a fixed value that no rule relates to anything but
/// itself. Only `defined(...)`, which states C's definedness, still owes it.
/// Signed `MIN / -1` overflows the format, and like `+`, `-` and `*` it owes
/// its no-overflow domain either way.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum SpecDivision {
    Total,
    CDefined,
}

pub(in crate::kernel) fn apply_spec_machine_arithmetic(
    op: MachineBinaryOp,
    division: SpecDivision,
    left: &ProgramValue,
    right: &ProgramValue,
    facts: &ExecutionFacts,
    inherited: &[ProofObligation],
) -> Option<ExpressionPath> {
    // Adding a zero tag discards the pointer carrier, as in C execution.
    // Use the logical operator on its numeric word so the written sum
    // survives in a specification, including after contract substitution.
    let zero_tag = |value: &ProgramValue| {
        !matches!(value, ProgramValue::PointerInteger(_))
            && super::super::pointer_tags::tag_word(value)
                .is_some_and(|bits| MachineOperandView::Shared(&bits).uint64_constant() == Some(0))
    };
    let (left, right) = match (op, left, right) {
        (MachineBinaryOp::Add, ProgramValue::PointerInteger(_), tag) if zero_tag(tag) => {
            (left.numeric_value(), right)
        }
        (MachineBinaryOp::Add, tag, ProgramValue::PointerInteger(_)) if zero_tag(tag) => {
            (left, right.numeric_value())
        }
        _ => (left, right),
    };
    if matches!(
        left,
        ProgramValue::Pointer(_) | ProgramValue::PointerInteger(_)
    ) || matches!(
        right,
        ProgramValue::Pointer(_) | ProgramValue::PointerInteger(_)
    ) {
        return None;
    }
    if matches!(left, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || matches!(right, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
    {
        return wide::apply(op, division, left, right, facts, inherited);
    }
    if matches!(op, MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight) {
        return apply_spec_shift(op, left, right, facts, inherited);
    }
    let (left, right) = promote_program_bool_scalar_operands(left.clone(), right.clone());
    match scalar_width(&left, &right)? {
        ScalarWidth::UInt64 => {
            return retained_uint64_spec_arithmetic(op, division, left, right, facts, inherited);
        }
        ScalarWidth::Int64 => {
            let (result, required) =
                crate::kernel::spec::logical_int64_binary(op, division, &left, &right)?;
            let mut obligations = inherited.to_vec();
            obligations.extend(required);
            return Some(ExpressionPath {
                outcome: ExpressionOutcome::Value(ProgramValue::Int64(result)),
                facts: facts.clone(),
                obligations,
            });
        }
        ScalarWidth::Int32 | ScalarWidth::UInt32 => {}
    }
    let (left, right, width) = apply_program_scalar_terms(left, right)?;
    let format = width.format();
    let mut obligations = inherited.to_vec();
    let mut domain = Vec::new();
    if matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::Remainder) {
        if division == SpecDivision::CDefined {
            let zero = KernelTerm::machine_word(format, 0);
            domain.push(Proposition::condition_is(
                StoredConditionTerm::machine_compare(
                    format,
                    crate::kernel::CompareRelation::Equal,
                    [
                        MachineOperandView::Shared(&right),
                        MachineOperandView::Shared(&zero),
                    ],
                ),
                false,
            ));
        }
        if format.format().is_signed() {
            domain.push(Proposition::signed_division_exclusion_views(
                format,
                MachineOperandView::Shared(&left),
                MachineOperandView::Shared(&right),
            ));
        }
    } else if format.format().is_signed() {
        domain.push(Proposition::signed_arithmetic_domain_views(
            format,
            op,
            MachineOperandView::Shared(&left),
            MachineOperandView::Shared(&right),
        ));
    }
    if let Some(domain) = Proposition::arithmetic_domain(domain) {
        obligations.push(
            ProofObligation::evaluation_domain(domain)
                .with_context("arithmetic expression is defined"),
        );
    }
    let term = KernelTerm::logical_machine_binary(
        format,
        op,
        [
            MachineOperandView::Shared(&left),
            MachineOperandView::Shared(&right),
        ],
    );
    Some(ExpressionPath {
        outcome: ExpressionOutcome::Value(word32_value(term)),
        facts: facts.clone(),
        obligations,
    })
}

fn retained_uint64_spec_arithmetic(
    op: MachineBinaryOp,
    division: SpecDivision,
    left: ProgramValue,
    right: ProgramValue,
    facts: &ExecutionFacts,
    inherited: &[ProofObligation],
) -> Option<ExpressionPath> {
    let format = MachineIntegerType::UInt64;
    let left = promote_uint64_operator_input(left)?;
    let right = promote_uint64_operator_input(right)?.into_operator_root();
    let mut obligations = inherited.to_vec();
    if matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::Remainder)
        && division == SpecDivision::CDefined
    {
        let zero = KernelTerm::machine_word(format, 0);
        let condition = StoredConditionTerm::machine_compare_views(
            format,
            CompareRelation::Equal,
            [&right, &zero].map(MachineOperandView::Shared),
        );
        if let Some(domain) =
            Proposition::arithmetic_domain(vec![Proposition::condition_is(condition, false)])
        {
            obligations.push(
                ProofObligation::evaluation_domain(domain)
                    .with_context("arithmetic expression is defined"),
            );
        }
    }
    let result = left.operator_logical_binary(op, right).ok()?;
    Some(ExpressionPath {
        outcome: ExpressionOutcome::Value(ProgramValue::UInt64(result)),
        facts: facts.clone(),
        obligations,
    })
}

/// Shifts promote their operands independently. In particular, a wide count
/// must be checked before narrowing it to the shifted word's representation.
fn apply_spec_shift(
    op: MachineBinaryOp,
    left: &ProgramValue,
    right: &ProgramValue,
    facts: &ExecutionFacts,
    inherited: &[ProofObligation],
) -> Option<ExpressionPath> {
    apply_spec_shift_with_count_width(op, left, right, facts, inherited, None)
}

/// Rust keeps the original operand width, including narrow words. Left shifts
/// shift unsigned bits and reinterpret the result; right shifts retain the
/// signed operand for arithmetic sign extension. Only the count is partial.
pub(in crate::kernel) fn apply_spec_rust_shift(
    op: MachineBinaryOp,
    left: &ProgramValue,
    right: &ProgramValue,
    facts: &ExecutionFacts,
    inherited: &[ProofObligation],
) -> Option<ExpressionPath> {
    use crate::kernel::machine_integer::conversion::convert_value;
    if matches!(right.numeric_value(), ProgramValue::Bool(_)) {
        return None;
    }
    let left = left.numeric_value();
    let (format, bits) = match left {
        ProgramValue::Int8(_) => (MachineIntegerType::Int8, 8),
        ProgramValue::UInt8(_) => (MachineIntegerType::UInt8, 8),
        ProgramValue::Int16(_) => (MachineIntegerType::Int16, 16),
        ProgramValue::UInt16(_) => (MachineIntegerType::UInt16, 16),
        ProgramValue::Int32(_) => (MachineIntegerType::Int32, 32),
        ProgramValue::UInt32(_) => (MachineIntegerType::UInt32, 32),
        ProgramValue::Int64(_) => (MachineIntegerType::Int64, 64),
        ProgramValue::UInt64(_) => (MachineIntegerType::UInt64, 64),
        _ => return None,
    };
    if bits == 64
        && let ProgramValue::UInt64(count) = right.numeric_value()
    {
        // Rust's unsigned intermediate is a producer of the shift, not a
        // public result. Keep it typed through the final signed observation.
        let left = match left {
            // The previous shift already owns its written children. A
            // numeric re-import can export a cast inside that operation.
            ProgramValue::Int64(word) => word.clone().into_operator_root(),
            ProgramValue::UInt64(word) => word.clone().into_operator_root(),
            _ => unreachable!("64-bit shift carrier"),
        };
        let count = count.clone().into_operator_root();
        let (root, required) =
            crate::kernel::spec::execution_rust_shift_with_uint64_count(op, &left.into(), count)?;
        let result = match format {
            MachineIntegerType::UInt64 => {
                ProgramValue::UInt64(RetainedUInt64::from_operator_result(root).ok()?)
            }
            _ => written_mixed_shift_result(format, root)?,
        };
        let mut obligations = inherited.to_vec();
        obligations.extend(required);
        return Some(ExpressionPath {
            outcome: ExpressionOutcome::Value(result),
            facts: facts.clone(),
            obligations,
        });
    }
    let operand = if op == MachineBinaryOp::ShiftLeft {
        convert_value(
            left.clone(),
            if bits == 64 {
                MachineIntegerType::UInt64
            } else {
                MachineIntegerType::UInt32
            },
        )?
    } else {
        left.clone()
    };
    let mut path =
        apply_spec_shift_with_count_width(op, &operand, right, facts, inherited, Some(bits))?;
    let ExpressionOutcome::Value(value) = path.outcome else {
        return None;
    };
    // A narrow left shift by a 32-bit count is the narrow type's native shift
    // (decision G4), as in `shared_machine::shifts::rust`; the count's range
    // obligation above is kept.
    if op == MachineBinaryOp::ShiftLeft
        && let Some(native) = crate::kernel::spec::execution_narrow_binary(
            format,
            op,
            &left.clone().into(),
            &right.clone().into(),
        )
    {
        path.outcome =
            ExpressionOutcome::Value(crate::kernel::ExecutionValue::Shared(native).into_native());
        return Some(path);
    }
    path.outcome = ExpressionOutcome::Value(convert_value(value, format)?);
    Some(path)
}

fn apply_spec_shift_with_count_width(
    op: MachineBinaryOp,
    left: &ProgramValue,
    right: &ProgramValue,
    facts: &ExecutionFacts,
    inherited: &[ProofObligation],
    count_width: Option<u32>,
) -> Option<ExpressionPath> {
    if let ProgramValue::UInt64(word) = left.numeric_value() {
        return retained_uint64_spec_shift(op, word.clone(), right, facts, inherited, count_width);
    }
    if matches!(left.numeric_value(), ProgramValue::Int64(_))
        || matches!(
            right.numeric_value(),
            ProgramValue::Int64(_) | ProgramValue::UInt64(_)
        )
    {
        let operands = match right.numeric_value() {
            ProgramValue::UInt64(count) => shift_operands_with_retained_count(left, count)?,
            _ => shift_operands_with_signed_word(left, right)?,
        };
        let format = operands.format;
        let mut obligations = inherited.to_vec();
        obligations.extend(operands.logical_domain(op, count_width));
        let result = written_mixed_shift_result(format, operands.logical_result(op))?;
        return Some(ExpressionPath {
            outcome: ExpressionOutcome::Value(result),
            facts: facts.clone(),
            obligations,
        });
    }
    let width = scalar_width(left, left)?;
    let left = promote_program_path_root(left, width.format())?;
    let (right, unsigned_count, right_is_wide) = promote_program_shift_count(right.clone())?;
    let wide = matches!(width, ScalarWidth::Int64 | ScalarWidth::UInt64);
    let cast = |encoding, source, destination, operand: &KernelTerm| {
        KernelTerm::machine_cast_folded(
            encoding,
            source,
            destination,
            MachineOperandView::Shared(operand),
        )
    };
    let count = if wide && !right_is_wide {
        use crate::kernel::MachineCastSpelling as E;
        if unsigned_count {
            cast(
                E::UInt64From32,
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt64,
                &right,
            )
        } else {
            cast(
                E::Int64From32,
                MachineIntegerType::Int32,
                MachineIntegerType::Int64,
                &right,
            )
        }
    } else {
        right
    };
    let count_format = match (wide || right_is_wide, unsigned_count) {
        (false, false) => MachineIntegerType::Int32,
        (false, true) => MachineIntegerType::UInt32,
        (true, false) => MachineIntegerType::Int64,
        (true, true) => MachineIntegerType::UInt64,
    };
    let constant = |format, value: u32| KernelTerm::machine_word(format, value.into());
    let mut obligations = inherited.to_vec();
    let mut domain = Vec::new();
    let mut require_false = |condition: StoredConditionTerm| {
        if PureFactContext::decide_intrinsic_operand(condition.producer_view()) != Some(false) {
            domain.push(Proposition::condition_is(condition, false));
        }
    };
    if !unsigned_count {
        require_false(StoredConditionTerm::machine_compare(
            count_format,
            crate::kernel::CompareRelation::LessThan,
            [
                MachineOperandView::Shared(&count),
                MachineOperandView::Shared(&constant(count_format, 0)),
            ],
        ));
    }
    require_false(StoredConditionTerm::machine_compare(
        count_format,
        crate::kernel::CompareRelation::GreaterEqual,
        [
            MachineOperandView::Shared(&count),
            MachineOperandView::Shared(&constant(
                count_format,
                count_width.unwrap_or(if wide { 64 } else { 32 }),
            )),
        ],
    ));
    let count = if !wide && right_is_wide {
        cast(
            crate::kernel::MachineCastSpelling::UInt32From64,
            MachineIntegerType::UInt64,
            MachineIntegerType::UInt32,
            &count,
        )
    } else {
        count
    };
    if op == MachineBinaryOp::ShiftLeft && matches!(width, ScalarWidth::Int32 | ScalarWidth::Int64)
    {
        require_false(StoredConditionTerm::machine_compare(
            width.format(),
            crate::kernel::CompareRelation::LessThan,
            [
                MachineOperandView::Shared(&left),
                MachineOperandView::Shared(&constant(width.format(), 0)),
            ],
        ));
        domain.push(Proposition::condition_is(
            StoredConditionTerm::signed_shift_result_fits(
                width.format(),
                MachineOperandView::Shared(&left),
                MachineOperandView::Shared(&count),
                unsigned_count,
            ),
            true,
        ));
    }
    if let Some(domain) = Proposition::arithmetic_domain(domain) {
        obligations.push(
            ProofObligation::evaluation_domain(domain).with_context("shift expression is defined"),
        );
    }
    let term = KernelTerm::logical_machine_binary(
        width.format(),
        op,
        [
            MachineOperandView::Shared(&left),
            MachineOperandView::Shared(&count),
        ],
    );
    Some(ExpressionPath {
        outcome: ExpressionOutcome::Value(match width {
            ScalarWidth::Int32 | ScalarWidth::UInt32 => word32_value(term),
            ScalarWidth::Int64 => {
                ProgramValue::Int64(RetainedInt64::from_operator_result(term).ok()?)
            }
            ScalarWidth::UInt64 => unreachable!("retained logical UInt64 shift"),
        }),
        facts: facts.clone(),
        obligations,
    })
}

fn retained_uint64_spec_shift(
    op: MachineBinaryOp,
    left: RetainedUInt64,
    right: &ProgramValue,
    facts: &ExecutionFacts,
    inherited: &[ProofObligation],
    count_width: Option<u32>,
) -> Option<ExpressionPath> {
    let (count, negative, too_large) =
        retained_uint64_shift_count(right.clone(), count_width.unwrap_or(64))?;
    let mut domain = Vec::new();
    let mut require_false = |condition: StoredConditionTerm| {
        if PureFactContext::decide_intrinsic_operand(condition.producer_view()) != Some(false) {
            domain.push(Proposition::condition_is(condition, false));
        }
    };
    if let Some(negative) = negative {
        require_false(negative);
    }
    require_false(too_large);
    let mut obligations = inherited.to_vec();
    if let Some(domain) = Proposition::arithmetic_domain(domain) {
        obligations.push(
            ProofObligation::evaluation_domain(domain).with_context("shift expression is defined"),
        );
    }
    let result = left.operator_logical_binary(op, count).ok()?;
    Some(ExpressionPath {
        outcome: ExpressionOutcome::Value(ProgramValue::UInt64(result)),
        facts: facts.clone(),
        obligations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_shift_carrier_discharges_only_established_count_domains() {
        let left = ProgramValue::Int8(crate::kernel::RetainedInt8::from_written_word(
            OldMachineTerm::var(Variable(991_500)),
        ));
        let count = OldMachineTerm::var(Variable(991_501));
        let right = uint32(count.clone());
        let bound =
            StoredConditionTerm::unsigned_less_than(count, OldMachineTerm::uint32_constant(8));
        let empty = PureFactContext::new();
        let defined = empty.clone().assume_condition_field(bound.clone(), true);
        let invalid = empty.clone().assume_condition_field(bound, false);
        let structural = apply_spec_rust_shift(
            MachineBinaryOp::ShiftLeft,
            &left,
            &right,
            &ExecutionFacts::default(),
            &[],
        )
        .unwrap();
        assert_eq!(structural.obligations.len(), 1);
        for (context, pending) in [(&empty, 1), (&defined, 0), (&invalid, 1)] {
            let paths = apply_rust_shift_left(
                left.clone(),
                right.clone(),
                ExecutionFacts::default(),
                vec![],
                context,
            );
            assert_eq!(paths.len(), 1);
            assert_eq!(paths[0].outcome, structural.outcome);
            assert_eq!(paths[0].obligations.len(), pending);
            assert!(paths[0].obligations.iter().all(|debt| !debt.is_assumable()));
        }
        let pending = ProofObligation::new(structural.obligations[0].proposition().clone());
        let paths = apply_rust_shift_left(
            left,
            right,
            ExecutionFacts::default(),
            vec![pending.clone()],
            &empty,
        );
        assert_eq!(paths[0].outcome, structural.outcome);
        assert_eq!(
            paths[0].obligations.len(),
            2,
            "an inherited pending debt cannot prove the count"
        );
        assert_eq!(paths[0].obligations[0], pending);
    }

    #[test]
    fn logical_shifts_keep_values_for_invalid_counts_and_operands() {
        for (left, right, op) in [
            (int32(1), int32(32), MachineBinaryOp::ShiftRight),
            (int32(1), int32(u32::MAX), MachineBinaryOp::ShiftLeft),
            (int32(u32::MAX), int32(1), MachineBinaryOp::ShiftLeft),
            (int32(i32::MAX as u32), int32(1), MachineBinaryOp::ShiftLeft),
            (
                ProgramValue::uint64_literal(1),
                int32(64),
                MachineBinaryOp::ShiftLeft,
            ),
            // Narrowing the count first would silently turn this into zero.
            (
                int32(1),
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(1 << 32)),
                MachineBinaryOp::ShiftRight,
            ),
        ] {
            let path = apply_spec_machine_arithmetic(
                op,
                SpecDivision::Total,
                &left,
                &right,
                &ExecutionFacts::default(),
                &[],
            )
            .unwrap();
            assert!(matches!(path.outcome, ExpressionOutcome::Value(_)));
            assert!(path.facts.is_empty());
            assert!(
                path.obligations.iter().any(
                    |obligation| !PureFactContext::new().proves_exact(obligation.proposition())
                )
            );
            assert!(
                path.obligations
                    .iter()
                    .all(|obligation| !obligation.is_assumable())
            );
        }
    }

    #[test]
    fn logical_shift_value_agrees_with_program_for_defined_mixed_width_operands() {
        let values = [
            crate::kernel::test_terms::int32_literal_value(8),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(8),
            )),
            ProgramValue::int64_literal(8),
            ProgramValue::uint64_literal(8),
        ];
        let counts = [
            crate::kernel::test_terms::int32_literal_value(2),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(2),
            )),
            ProgramValue::int64_literal(2),
            ProgramValue::uint64_literal(2),
        ];
        for left in &values {
            for right in &counts {
                for op in [MachineBinaryOp::ShiftLeft, MachineBinaryOp::ShiftRight] {
                    let logical = apply_spec_machine_arithmetic(
                        op,
                        SpecDivision::Total,
                        left,
                        right,
                        &ExecutionFacts::default(),
                        &[],
                    )
                    .unwrap();
                    let apply = if op == MachineBinaryOp::ShiftLeft {
                        apply_program_shift_left
                    } else {
                        apply_program_shift_right
                    };
                    let executed = apply(
                        left.clone(),
                        right.clone(),
                        ExecutionFacts::default(),
                        vec![],
                        &PureFactContext::new(),
                    );
                    assert_eq!(executed.len(), 1);
                    assert_eq!(logical.outcome, executed[0].outcome);
                    assert!(logical.obligations.is_empty());
                }
            }
        }
    }

    #[test]
    fn logical_arithmetic_retains_domains_for_every_machine_format() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftLeft,
                MachineBinaryOp::ShiftRight,
            ] {
                let wrap = |term| match format {
                    MachineIntegerType::Int32 => crate::kernel::int32(term),
                    MachineIntegerType::UInt32 => {
                        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(term))
                    }
                    MachineIntegerType::Int64 => {
                        ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(term))
                    }
                    MachineIntegerType::UInt64 => {
                        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(term))
                    }
                    _ => unreachable!(),
                };
                let left = OldMachineTerm::var(Variable(991_000));
                let right = OldMachineTerm::var(Variable(991_001));
                for mode in [SpecDivision::Total, SpecDivision::CDefined] {
                    let path = apply_spec_machine_arithmetic(
                        op,
                        mode,
                        &wrap(left.clone()),
                        &wrap(right.clone()),
                        &ExecutionFacts::default(),
                        &[],
                    )
                    .unwrap();
                    assert_eq!(
                        path.outcome,
                        ExpressionOutcome::Value(wrap(OldMachineTerm::machine_binary(
                            format,
                            op,
                            left.clone(),
                            right.clone()
                        )))
                    );
                    assert!(path.facts.is_empty());
                    let signed = matches!(
                        format,
                        MachineIntegerType::Int32 | MachineIntegerType::Int64
                    );
                    let division =
                        matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::Remainder);
                    let shift =
                        matches!(op, MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight);
                    // Unsigned division is total; only C's definedness owes
                    // its nonzero divisor.
                    assert_eq!(
                        path.obligations.len(),
                        usize::from(
                            signed || shift || (division && mode == SpecDivision::CDefined)
                        )
                    );
                    assert!(path.obligations.iter().all(|debt| !debt.is_assumable()));
                }
            }
        }
    }

    #[test]
    fn symbolic_arithmetic_retains_cancellation_and_identity_nodes() {
        let x = OldMachineTerm::var(Variable(991_100));
        let one = OldMachineTerm::constant(1);
        let sum = OldMachineTerm::logical_machine_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            x.clone(),
            one.clone(),
        );
        for (op, left, right) in [
            (MachineBinaryOp::Subtract, sum, x.clone()),
            (MachineBinaryOp::Subtract, x.clone(), x.clone()),
            (MachineBinaryOp::Add, x.clone(), OldMachineTerm::constant(0)),
            (
                MachineBinaryOp::Multiply,
                x.clone(),
                OldMachineTerm::constant(0),
            ),
            (MachineBinaryOp::Divide, x, one),
        ] {
            let path = apply_spec_machine_arithmetic(
                op,
                SpecDivision::Total,
                &crate::kernel::int32(left.clone()),
                &crate::kernel::int32(right.clone()),
                &ExecutionFacts::default(),
                &[],
            )
            .unwrap();
            assert_eq!(
                path.outcome,
                ExpressionOutcome::Value(crate::kernel::int32(OldMachineTerm::written_binary(
                    MachineIntegerType::Int32,
                    op,
                    left,
                    right
                )))
            );
        }
    }

    #[test]
    fn statically_undefined_arithmetic_still_names_its_value_and_owes_false() {
        for (op, left, right) in [
            (MachineBinaryOp::Add, i32::MAX, 1),
            (MachineBinaryOp::Subtract, i32::MIN, 1),
            (MachineBinaryOp::Multiply, i32::MAX, 2),
            (MachineBinaryOp::Remainder, i32::MIN, -1),
            (MachineBinaryOp::Divide, i32::MIN, -1),
        ] {
            let path = apply_spec_machine_arithmetic(
                op,
                SpecDivision::Total,
                &int32(left as u32),
                &int32(right as u32),
                &ExecutionFacts::default(),
                &[],
            )
            .unwrap();
            assert!(matches!(path.outcome, ExpressionOutcome::Value(_)));
            assert!(
                path.obligations
                    .iter()
                    .any(|debt| !PureFactContext::new().proves_exact(debt.proposition()))
            );
        }
    }

    #[test]
    fn a_zero_divisor_is_owed_only_by_program_definedness_and_keeps_the_opaque_quotient() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let word = |value: i64| {
                crate::kernel::machine_integer::range::constant_word(format, &value.into()).unwrap()
            };
            let wrap = |term| match format {
                MachineIntegerType::Int32 => crate::kernel::int32(term),
                MachineIntegerType::UInt32 => {
                    ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(term))
                }
                MachineIntegerType::Int64 => {
                    ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(term))
                }
                MachineIntegerType::UInt64 => {
                    ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(term))
                }
                _ => unreachable!(),
            };
            for op in [MachineBinaryOp::Divide, MachineBinaryOp::Remainder] {
                let (left, right) = (word(7), word(0));
                let total = apply_spec_machine_arithmetic(
                    op,
                    SpecDivision::Total,
                    &wrap(left.clone()),
                    &wrap(right.clone()),
                    &ExecutionFacts::default(),
                    &[],
                )
                .unwrap();
                // No value is chosen: the quotient stays an operation node.
                assert_eq!(
                    total.outcome,
                    ExpressionOutcome::Value(wrap(OldMachineTerm::written_binary(
                        format,
                        op,
                        left.clone(),
                        right.clone()
                    )))
                );
                assert!(total.obligations.is_empty());
                let defined = apply_spec_machine_arithmetic(
                    op,
                    SpecDivision::CDefined,
                    &wrap(left),
                    &wrap(right),
                    &ExecutionFacts::default(),
                    &[],
                )
                .unwrap();
                assert_eq!(defined.outcome, total.outcome);
                assert!(
                    defined
                        .obligations
                        .iter()
                        .any(|debt| !PureFactContext::new().proves_exact(debt.proposition()))
                );
            }
        }
    }
}
