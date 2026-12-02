use super::*;
use crate::kernel::binary_node;
use crate::kernel::binary_term;
use crate::kernel::{CompareRelation, MachineIntegerType, StoredConditionTerm};
use MachineIntegerType::Int32;

pub(in crate::surface) fn spec_range_membership_proposition(
    start: SpecExpression,
    item: SpecExpression,
    end: SpecExpression,
) -> SpecProposition {
    SpecProposition::And(
        Box::new(SpecProposition::Comparison {
            left: start,
            operator: KernelComparisonOperator::LessEqual,
            right: item.clone(),
        }),
        Box::new(SpecProposition::Comparison {
            left: item,
            operator: KernelComparisonOperator::LessThan,
            right: end,
        }),
    )
}

/// Read a written 32-bit literal at its own spelling. An unsized word with
/// bits above its declared width cannot supply a numeric operand.
fn word32_literal(term: &OldMachineTerm) -> Option<(MachineIntegerType, u32)> {
    let (format, bits) = term.written_literal_bits()?;
    if matches!(format, Int32 | MachineIntegerType::UInt32) {
        Some((format, u32::try_from(bits).ok()?))
    } else {
        None
    }
}

pub(in crate::surface) fn bitvector32_add(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> OldMachineTerm {
    let left_literal = word32_literal(&left);
    let right_literal = word32_literal(&right);
    if let (Some((_, a)), Some((_, b))) = (left_literal, right_literal) {
        return OldMachineTerm::constant(a.wrapping_add(b));
    }
    match (&left, &right) {
        (_, binary_term!(Int32, Subtract, base, subtrahend))
            if let Some((Int32, bits)) = left_literal
                && word32_literal(subtrahend) == Some((Int32, bits)) =>
        {
            base.as_ref().clone()
        }
        (binary_term!(Int32, Subtract, base, subtrahend), _)
            if let Some((_, bits)) = right_literal
                && word32_literal(subtrahend) == Some((Int32, bits)) =>
        {
            base.as_ref().clone()
        }
        (
            binary_term!(Int32, Subtract, zero, subtrahend),
            binary_term!(Int32, Add, base, addend),
        ) if word32_literal(zero) == Some((Int32, 0)) && subtrahend == base => {
            addend.as_ref().clone()
        }
        (
            binary_term!(Int32, Subtract, zero, subtrahend),
            binary_term!(Int32, Add, addend, base),
        ) if word32_literal(zero) == Some((Int32, 0)) && subtrahend == base => {
            addend.as_ref().clone()
        }
        (
            binary_term!(Int32, Add, base, addend),
            binary_term!(Int32, Subtract, zero, subtrahend),
        ) if word32_literal(zero) == Some((Int32, 0)) && base == subtrahend => {
            addend.as_ref().clone()
        }
        (
            binary_term!(Int32, Add, addend, base),
            binary_term!(Int32, Subtract, zero, subtrahend),
        ) if word32_literal(zero) == Some((Int32, 0)) && base == subtrahend => {
            addend.as_ref().clone()
        }
        _ if matches!(right_literal, Some((_, 0))) => left,
        _ if left_literal == Some((Int32, 0)) => right,
        _ => binary_node!(Int32, Add, Box::new(left), Box::new(right)),
    }
}

pub(in crate::surface) fn bitvector32_subtract(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> OldMachineTerm {
    match (word32_literal(&left), word32_literal(&right)) {
        (Some((_, a)), Some((_, b))) => return OldMachineTerm::constant(a.wrapping_sub(b)),
        (_, Some((_, 0))) => return left,
        _ => {}
    }
    match (&left, &right) {
        _ if left == right => OldMachineTerm::constant(0),
        (
            binary_term!(Int32, Add, left_base, left_addend),
            binary_term!(Int32, Add, right_base, right_addend),
        ) if left_base == right_base => {
            bitvector32_subtract(left_addend.as_ref().clone(), right_addend.as_ref().clone())
        }
        (
            binary_term!(Int32, Add, left_base, left_addend),
            binary_term!(Int32, Add, right_base, right_addend),
        ) if left_base == right_addend => {
            bitvector32_subtract(left_addend.as_ref().clone(), right_base.as_ref().clone())
        }
        (
            binary_term!(Int32, Add, left_base, left_addend),
            binary_term!(Int32, Add, right_base, right_addend),
        ) if left_addend == right_base => {
            bitvector32_subtract(left_base.as_ref().clone(), right_addend.as_ref().clone())
        }
        (
            binary_term!(Int32, Add, left_base, left_addend),
            binary_term!(Int32, Add, right_base, right_addend),
        ) if left_addend == right_addend => {
            bitvector32_subtract(left_base.as_ref().clone(), right_base.as_ref().clone())
        }
        (binary_term!(Int32, Add, left_base, left_addend), _) if left_base.as_ref() == &right => {
            left_addend.as_ref().clone()
        }
        (binary_term!(Int32, Add, left_base, left_addend), _) if left_addend.as_ref() == &right => {
            left_base.as_ref().clone()
        }
        (_, binary_term!(Int32, Add, right_base, right_addend)) if &left == right_base.as_ref() => {
            bitvector32_subtract(OldMachineTerm::constant(0), right_addend.as_ref().clone())
        }
        (_, binary_term!(Int32, Add, right_base, right_addend))
            if &left == right_addend.as_ref() =>
        {
            bitvector32_subtract(OldMachineTerm::constant(0), right_base.as_ref().clone())
        }
        _ => binary_node!(Int32, Subtract, Box::new(left), Box::new(right)),
    }
}

pub(in crate::surface) fn bitvector32_multiply(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> OldMachineTerm {
    match (word32_literal(&left), word32_literal(&right)) {
        (Some((_, left)), Some((_, right))) => OldMachineTerm::constant(left.wrapping_mul(right)),
        (_, Some((_, 1))) => left,
        (Some((Int32, 1)), _) => right,
        (_, Some((_, 0))) | (Some((Int32, 0)), _) => OldMachineTerm::constant(0),
        _ => binary_node!(Int32, Multiply, Box::new(left), Box::new(right)),
    }
}

pub(in crate::surface) fn bitvector32_divide(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> Result<OldMachineTerm, String> {
    match (word32_literal(&left), word32_literal(&right)) {
        (_, Some((_, 0))) => Err("division by zero in proposition".to_string()),
        (Some((_, left)), Some((_, right)))
            if left == i32::MIN as u32 && right == (-1i32) as u32 =>
        {
            Err("signed division overflow in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => Ok(OldMachineTerm::constant(
            ((left as i32) / (right as i32)) as u32,
        )),
        (_, Some((_, 1))) => Ok(left),
        _ => Ok(binary_node!(Int32, Divide, Box::new(left), Box::new(right))),
    }
}

pub(in crate::surface) fn bitvector32_remainder(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> Result<OldMachineTerm, String> {
    match (word32_literal(&left), word32_literal(&right)) {
        (_, Some((_, 0))) => Err("division by zero in proposition".to_string()),
        (Some((_, left)), Some((_, right)))
            if left == i32::MIN as u32 && right == (-1i32) as u32 =>
        {
            Err("signed division overflow in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => Ok(OldMachineTerm::constant(
            ((left as i32) % (right as i32)) as u32,
        )),
        (_, Some((_, 1))) => Ok(OldMachineTerm::constant(0)),
        _ => Ok(binary_node!(
            Int32,
            Remainder,
            Box::new(left),
            Box::new(right)
        )),
    }
}

pub(in crate::surface) fn bitvector32_shift_count(right: u32) -> Option<u32> {
    let right = right as i32;
    (0..32).contains(&right).then_some(right as u32)
}

pub(in crate::surface) fn bitvector32_shift_left(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> Result<OldMachineTerm, String> {
    match (word32_literal(&left), word32_literal(&right)) {
        (_, Some((_, right))) if bitvector32_shift_count(right).is_none() => {
            Err("invalid shift count in proposition".to_string())
        }
        (Some((Int32, left)), _) if (left as i32) < 0 => {
            Err("left shift of negative value in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => {
            let count =
                bitvector32_shift_count(right).expect("constant shift count was checked above");
            let shifted = ((left as i32) as i64) << count;
            if shifted > i64::from(i32::MAX) {
                Err("signed left shift overflow in proposition".to_string())
            } else {
                Ok(OldMachineTerm::constant((shifted as i32) as u32))
            }
        }
        _ => Ok(binary_node!(
            Int32,
            ShiftLeft,
            Box::new(left),
            Box::new(right)
        )),
    }
}

pub(in crate::surface) fn bitvector32_shift_right(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> Result<OldMachineTerm, String> {
    match (word32_literal(&left), word32_literal(&right)) {
        (_, Some((_, right))) if bitvector32_shift_count(right).is_none() => {
            Err("invalid shift count in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => {
            let count =
                bitvector32_shift_count(right).expect("constant shift count was checked above");
            Ok(OldMachineTerm::constant(((left as i32) >> count) as u32))
        }
        (_, Some((_, 0))) => Ok(left),
        _ => Ok(binary_node!(
            Int32,
            ShiftRight,
            Box::new(left),
            Box::new(right),
        )),
    }
}

pub(in crate::surface) fn bitvector32_and(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> OldMachineTerm {
    match (word32_literal(&left), word32_literal(&right)) {
        (Some((_, left)), Some((_, right))) => OldMachineTerm::constant(left & right),
        (_, Some((_, 0xFFFF_FFFF))) => left,
        (Some((Int32, 0xFFFF_FFFF)), _) => right,
        (_, Some((_, 0))) | (Some((Int32, 0)), _) => OldMachineTerm::constant(0),
        _ if left == right => left,
        _ => binary_node!(Int32, BitwiseAnd, Box::new(left), Box::new(right)),
    }
}

pub(in crate::surface) fn bitvector32_or(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> OldMachineTerm {
    match (word32_literal(&left), word32_literal(&right)) {
        (Some((_, left)), Some((_, right))) => OldMachineTerm::constant(left | right),
        (_, Some((_, 0))) => left,
        (Some((Int32, 0)), _) => right,
        (_, Some((_, 0xFFFF_FFFF))) | (Some((Int32, 0xFFFF_FFFF)), _) => {
            OldMachineTerm::constant(u32::MAX)
        }
        _ if left == right => left,
        _ => binary_node!(Int32, BitwiseOr, Box::new(left), Box::new(right)),
    }
}

pub(in crate::surface) fn bitvector32_xor(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> OldMachineTerm {
    match (word32_literal(&left), word32_literal(&right)) {
        (Some((_, left)), Some((_, right))) => OldMachineTerm::constant(left ^ right),
        (_, Some((_, 0))) => left,
        (Some((Int32, 0)), _) => right,
        _ if left == right => OldMachineTerm::constant(0),
        _ => binary_node!(Int32, BitwiseXor, Box::new(left), Box::new(right)),
    }
}

pub(in crate::surface) fn bitvector32_not(value: OldMachineTerm) -> OldMachineTerm {
    if let Some((_, bits)) = word32_literal(&value) {
        return OldMachineTerm::constant(!bits);
    }
    match value {
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0 == crate::kernel::MachineIntegerType::Int32 =>
        {
            unary.written_child().clone()
        }
        value => OldMachineTerm::written_unary(
            MachineIntegerType::Int32,
            crate::kernel::MachineUnaryOp::BitwiseNot,
            value,
        ),
    }
}

pub(in crate::surface) fn signed_less_than(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::signed_word32_comparison(CompareRelation::LessThan, left, right)
}

pub(in crate::surface) fn signed_less_equal(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::signed_word32_comparison(CompareRelation::LessEqual, left, right)
}

pub(in crate::surface) fn signed_greater_than(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::signed_word32_comparison(CompareRelation::GreaterThan, left, right)
}

pub(in crate::surface) fn signed_greater_equal(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::signed_word32_comparison(CompareRelation::GreaterEqual, left, right)
}

pub(in crate::surface) fn bitvector32_equal(
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::signed_word32_comparison(CompareRelation::Equal, left, right)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermExport, MachineBinaryOp, VerificationSession};

    #[test]
    fn proposition_arithmetic_preserves_unrepresentable_words_and_shift_counts() {
        let _session = VerificationSession::enter();
        let written = |format, bits| {
            KernelTermExport::machine(&KernelTerm::written_machine_literal(format, bits)).unwrap()
        };
        let numerator = OldMachineTerm::constant(7);
        // The low 32 bits would turn the written divisor into zero.
        let divisor = written(MachineIntegerType::UInt32, 1 << 96);
        let division = bitvector32_divide(numerator.clone(), divisor.clone()).unwrap();
        assert_eq!(
            division,
            OldMachineTerm::Binary {
                format: Int32,
                op: MachineBinaryOp::Divide,
                left: Box::new(numerator.clone()),
                right: Box::new(divisor),
            }
        );
        let count = written(MachineIntegerType::UInt64, 2);
        let shift = bitvector32_shift_right(numerator.clone(), count.clone()).unwrap();
        assert_eq!(
            shift,
            OldMachineTerm::Binary {
                format: Int32,
                op: MachineBinaryOp::ShiftRight,
                left: Box::new(numerator),
                right: Box::new(count),
            }
        );
        assert_eq!(
            bitvector32_shift_right(OldMachineTerm::constant(i32::MIN as u32), 2u32.into()),
            Ok(OldMachineTerm::constant((i32::MIN >> 2) as u32))
        );
    }
}
