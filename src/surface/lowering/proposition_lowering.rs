use super::*;
use crate::kernel::MachineIntegerType;
use crate::kernel::binary_node;
use crate::kernel::binary_term;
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

/// A 32-bit word over retained roots, for the display-only index arithmetic
/// [`bitvector32_add`] and its siblings perform over written words.
type Root32 = crate::kernel::KernelTerm;

fn root32_literal(term: &Root32) -> Option<(MachineIntegerType, u32)> {
    let (format, bits) = crate::kernel::MachineOperandView::Shared(term).written_literal_bits()?;
    if matches!(format, Int32 | MachineIntegerType::UInt32) {
        Some((format, u32::try_from(bits).ok()?))
    } else {
        None
    }
}

/// The two operands of an `int32` `op` root.
pub(in crate::surface) fn root32_operands(
    term: &Root32,
    op: crate::kernel::MachineBinaryOp,
) -> Option<[&Root32; 2]> {
    match term.node() {
        crate::kernel::KernelTermNode::MachineBinary {
            format: Int32,
            operator,
            arguments,
        } if *operator == op => Some([&arguments[0], &arguments[1]]),
        _ => None,
    }
}

/// `x` for a root `0 - x`.
fn root32_negated(term: &Root32) -> Option<&Root32> {
    let [zero, subtrahend] = root32_operands(term, crate::kernel::MachineBinaryOp::Subtract)?;
    (root32_literal(zero) == Some((Int32, 0))).then_some(subtrahend)
}

pub(in crate::surface) fn root32_constant(bits: u32) -> Root32 {
    crate::kernel::KernelTerm::int32_literal(bits)
}

fn root32_node(op: crate::kernel::MachineBinaryOp, left: Root32, right: Root32) -> Root32 {
    crate::kernel::KernelTerm::machine_binary_shared(Int32, op, [left, right])
}

/// [`bitvector32_add`] over retained roots, with its folds.
pub(in crate::surface) fn root32_add(left: Root32, right: Root32) -> Root32 {
    use crate::kernel::MachineBinaryOp::{Add, Subtract};
    let left_literal = root32_literal(&left);
    let right_literal = root32_literal(&right);
    if let (Some((_, a)), Some((_, b))) = (left_literal, right_literal) {
        return root32_constant(a.wrapping_add(b));
    }
    if let Some([base, subtrahend]) = root32_operands(&right, Subtract)
        && let Some((Int32, bits)) = left_literal
        && root32_literal(subtrahend) == Some((Int32, bits))
    {
        return base.clone();
    }
    if let Some([base, subtrahend]) = root32_operands(&left, Subtract)
        && let Some((_, bits)) = right_literal
        && root32_literal(subtrahend) == Some((Int32, bits))
    {
        return base.clone();
    }
    for (negative, sum) in [(&left, &right), (&right, &left)] {
        if let Some(subtrahend) = root32_negated(negative)
            && let Some([a, b]) = root32_operands(sum, Add)
        {
            if subtrahend == b {
                return a.clone();
            }
            if subtrahend == a {
                return b.clone();
            }
        }
    }
    if matches!(right_literal, Some((_, 0))) {
        return left;
    }
    if left_literal == Some((Int32, 0)) {
        return right;
    }
    root32_node(Add, left, right)
}

/// [`bitvector32_subtract`] over retained roots, with its folds.
pub(in crate::surface) fn root32_subtract(left: Root32, right: Root32) -> Root32 {
    use crate::kernel::MachineBinaryOp::{Add, Subtract};
    match (root32_literal(&left), root32_literal(&right)) {
        (Some((_, a)), Some((_, b))) => return root32_constant(a.wrapping_sub(b)),
        (_, Some((_, 0))) => return left,
        _ => {}
    }
    if left == right {
        return root32_constant(0);
    }
    if let (Some([left_base, left_addend]), Some([right_base, right_addend])) =
        (root32_operands(&left, Add), root32_operands(&right, Add))
    {
        if left_base == right_base {
            return root32_subtract(left_addend.clone(), right_addend.clone());
        }
        if left_base == right_addend {
            return root32_subtract(left_addend.clone(), right_base.clone());
        }
        if left_addend == right_base {
            return root32_subtract(left_base.clone(), right_addend.clone());
        }
        if left_addend == right_addend {
            return root32_subtract(left_base.clone(), right_base.clone());
        }
    }
    if let Some([left_base, left_addend]) = root32_operands(&left, Add) {
        if left_base == &right {
            return left_addend.clone();
        }
        if left_addend == &right {
            return left_base.clone();
        }
    }
    if let Some([right_base, right_addend]) = root32_operands(&right, Add) {
        if &left == right_base {
            return root32_subtract(root32_constant(0), right_addend.clone());
        }
        if &left == right_addend {
            return root32_subtract(root32_constant(0), right_base.clone());
        }
    }
    root32_node(Subtract, left, right)
}

/// [`bitvector32_multiply`] over retained roots, with its folds.
pub(in crate::surface) fn root32_multiply(left: Root32, right: Root32) -> Root32 {
    match (root32_literal(&left), root32_literal(&right)) {
        (Some((_, left)), Some((_, right))) => root32_constant(left.wrapping_mul(right)),
        (_, Some((_, 1))) => left,
        (Some((Int32, 1)), _) => right,
        (_, Some((_, 0))) | (Some((Int32, 0)), _) => root32_constant(0),
        _ => root32_node(crate::kernel::MachineBinaryOp::Multiply, left, right),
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
        _ => binary_node!(Int32, Add, left, right),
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
        _ => binary_node!(Int32, Subtract, left, right),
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
        _ => binary_node!(Int32, Multiply, left, right),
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
        _ => Ok(binary_node!(Int32, Divide, left, right)),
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
        _ => Ok(binary_node!(Int32, Remainder, left, right)),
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
        _ => Ok(binary_node!(Int32, ShiftLeft, left, right)),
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
        _ => Ok(binary_node!(Int32, ShiftRight, left, right,)),
    }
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
            OldMachineTerm::written_binary(
                Int32,
                MachineBinaryOp::Divide,
                numerator.clone(),
                divisor
            )
        );
        let count = written(MachineIntegerType::UInt64, 2);
        let shift = bitvector32_shift_right(numerator.clone(), count.clone()).unwrap();
        assert_eq!(
            shift,
            OldMachineTerm::written_binary(Int32, MachineBinaryOp::ShiftRight, numerator, count)
        );
        assert_eq!(
            bitvector32_shift_right(OldMachineTerm::constant(i32::MIN as u32), 2u32.into()),
            Ok(OldMachineTerm::constant((i32::MIN >> 2) as u32))
        );
    }
}
