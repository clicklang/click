use super::*;
use crate::kernel::MachineBinaryOp;
use crate::kernel::MachineIntegerType;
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

/// A retained operand of Surface index arithmetic.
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

pub(in crate::surface) fn root32_add(left: Root32, right: Root32) -> Root32 {
    root32_add_with(left, right, Root32::eq)
}

// Diagnostics compare roots. Normalization and segment offsets compare
// written operands, including the selected point of a read.
pub(in crate::surface) fn root32_add_with(
    left: Root32,
    right: Root32,
    same: impl Fn(&Root32, &Root32) -> bool,
) -> Root32 {
    use MachineBinaryOp::{Add, Subtract};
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
            if same(subtrahend, a) {
                return b.clone();
            }
            if same(subtrahend, b) {
                return a.clone();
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

pub(in crate::surface) fn root32_subtract(left: Root32, right: Root32) -> Root32 {
    root32_subtract_with(&left, &right, Root32::eq)
}

/// Cancel shared summands iteratively, charging each selected pair once.
pub(in crate::surface) fn root32_subtract_with(
    left: &Root32,
    right: &Root32,
    same: impl Fn(&Root32, &Root32) -> bool,
) -> Root32 {
    use MachineBinaryOp::{Add, Subtract};
    let zero = std::cell::LazyCell::new(|| root32_constant(0));
    let (mut left, mut right) = (left, right);
    loop {
        crate::instrumentation::record_deterministic_work(1);
        let (a, b) = (root32_literal(left), root32_literal(right));
        if let (Some((_, a)), Some((_, b))) = (a, b) {
            return root32_constant(a.wrapping_sub(b));
        }
        if b.is_some_and(|(_, bits)| bits == 0) {
            return left.clone();
        }
        if same(left, right) {
            return (*zero).clone();
        }
        let left_sum = root32_operands(left, Add);
        let right_sum = root32_operands(right, Add);
        if let (Some(a), Some(b)) = (left_sum, right_sum)
            && let Some((i, j)) = [(0, 0), (0, 1), (1, 0), (1, 1)]
                .into_iter()
                .find(|&(i, j)| same(a[i], b[j]))
        {
            (left, right) = (a[1 - i], b[1 - j]);
            continue;
        }
        if let Some([a, b]) = left_sum {
            if same(a, right) {
                return b.clone();
            }
            if same(b, right) {
                return a.clone();
            }
        }
        if let Some([a, b]) = right_sum
            && let Some(rest) = if same(left, a) {
                Some(b)
            } else if same(left, b) {
                Some(a)
            } else {
                None
            }
        {
            (left, right) = (&zero, rest);
            continue;
        }
        return root32_node(Subtract, left.clone(), right.clone());
    }
}

pub(in crate::surface) fn root32_multiply(left: Root32, right: Root32) -> Root32 {
    match (root32_literal(&left), root32_literal(&right)) {
        (Some((_, left)), Some((_, right))) => root32_constant(left.wrapping_mul(right)),
        (_, Some((_, 1))) => left,
        (Some((Int32, 1)), _) => right,
        (_, Some((_, 0))) | (Some((Int32, 0)), _) => root32_constant(0),
        _ => root32_node(crate::kernel::MachineBinaryOp::Multiply, left, right),
    }
}

pub(in crate::surface) fn root32_divide(left: Root32, right: Root32) -> Result<Root32, String> {
    match (root32_literal(&left), root32_literal(&right)) {
        (_, Some((_, 0))) => Err("division by zero in proposition".to_string()),
        (Some((_, left)), Some((_, right)))
            if left == i32::MIN as u32 && right == (-1i32) as u32 =>
        {
            Err("signed division overflow in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => {
            Ok(root32_constant(((left as i32) / (right as i32)) as u32))
        }
        (_, Some((_, 1))) => Ok(left),
        _ => Ok(root32_node(MachineBinaryOp::Divide, left, right)),
    }
}

pub(in crate::surface) fn root32_remainder(left: Root32, right: Root32) -> Result<Root32, String> {
    match (root32_literal(&left), root32_literal(&right)) {
        (_, Some((_, 0))) => Err("division by zero in proposition".to_string()),
        (Some((_, left)), Some((_, right)))
            if left == i32::MIN as u32 && right == (-1i32) as u32 =>
        {
            Err("signed division overflow in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => {
            Ok(root32_constant(((left as i32) % (right as i32)) as u32))
        }
        (_, Some((_, 1))) => Ok(root32_constant(0)),
        _ => Ok(root32_node(MachineBinaryOp::Remainder, left, right)),
    }
}

pub(in crate::surface) fn root32_shift_count(right: u32) -> Option<u32> {
    let right = right as i32;
    (0..32).contains(&right).then_some(right as u32)
}

pub(in crate::surface) fn root32_shift_left(left: Root32, right: Root32) -> Result<Root32, String> {
    match (root32_literal(&left), root32_literal(&right)) {
        (_, Some((_, right))) if root32_shift_count(right).is_none() => {
            Err("invalid shift count in proposition".to_string())
        }
        (Some((Int32, left)), _) if (left as i32) < 0 => {
            Err("left shift of negative value in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => {
            let count = root32_shift_count(right).expect("constant shift count was checked above");
            let shifted = ((left as i32) as i64) << count;
            if shifted > i64::from(i32::MAX) {
                Err("signed left shift overflow in proposition".to_string())
            } else {
                Ok(root32_constant((shifted as i32) as u32))
            }
        }
        _ => Ok(root32_node(MachineBinaryOp::ShiftLeft, left, right)),
    }
}

pub(in crate::surface) fn root32_shift_right(
    left: Root32,
    right: Root32,
) -> Result<Root32, String> {
    match (root32_literal(&left), root32_literal(&right)) {
        (_, Some((_, right))) if root32_shift_count(right).is_none() => {
            Err("invalid shift count in proposition".to_string())
        }
        (Some((_, left)), Some((_, right))) => {
            let count = root32_shift_count(right).expect("constant shift count was checked above");
            Ok(root32_constant(((left as i32) >> count) as u32))
        }
        (_, Some((_, 0))) => Ok(left),
        _ => Ok(root32_node(MachineBinaryOp::ShiftRight, left, right)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTermExport, VerificationSession};

    #[test]
    fn proposition_arithmetic_preserves_unrepresentable_words_and_shift_counts() {
        let _session = VerificationSession::enter();
        let numerator = root32_constant(7);
        let divisor = Root32::written_machine_literal(MachineIntegerType::UInt32, 1 << 96);
        let count = Root32::written_machine_literal(MachineIntegerType::UInt64, 2);
        let exports = KernelTermExport::machine_export_count();
        let division = root32_divide(numerator.clone(), divisor.clone()).unwrap();
        assert_eq!(
            root32_operands(&division, MachineBinaryOp::Divide),
            Some([&numerator, &divisor])
        );
        let shift = root32_shift_right(numerator.clone(), count.clone()).unwrap();
        assert_eq!(
            root32_operands(&shift, MachineBinaryOp::ShiftRight),
            Some([&numerator, &count])
        );
        assert_eq!(
            root32_shift_right(root32_constant(i32::MIN as u32), root32_constant(2)),
            Ok(root32_constant((i32::MIN >> 2) as u32))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn signed_folds_preserve_wrapping_and_refusals() {
        let _session = VerificationSession::enter();
        let c = root32_constant;
        assert_eq!(root32_add(c(u32::MAX), c(1)), c(0));
        assert_eq!(root32_subtract(c(0), c(1)), c(u32::MAX));
        assert_eq!(root32_multiply(c(u32::MAX), c(2)), c(u32::MAX - 1));
        for fold in [root32_divide, root32_remainder] {
            assert_eq!(
                fold(c(1), c(0)).unwrap_err(),
                "division by zero in proposition"
            );
            assert_eq!(
                fold(c(i32::MIN as u32), c(u32::MAX)).unwrap_err(),
                "signed division overflow in proposition"
            );
        }
        assert_eq!(
            root32_divide(c((-7i32) as u32), c(3)),
            Ok(c((-2i32) as u32))
        );
        assert_eq!(root32_remainder(c((-7i32) as u32), c(3)), Ok(c(u32::MAX)));
        for shift in [root32_shift_left, root32_shift_right] {
            for count in [32, u32::MAX] {
                assert_eq!(
                    shift(c(u32::MAX), c(count)).unwrap_err(),
                    "invalid shift count in proposition"
                );
            }
        }
        assert_eq!(
            root32_shift_left(c(u32::MAX), c(0)).unwrap_err(),
            "left shift of negative value in proposition"
        );
        assert_eq!(
            root32_shift_left(c(1), c(31)).unwrap_err(),
            "signed left shift overflow in proposition"
        );
        assert_eq!(root32_shift_left(c(1), c(30)), Ok(c(1 << 30)));
    }
}
