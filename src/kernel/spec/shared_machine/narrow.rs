//! Annotated narrow ring operations keep their native modular reading.
use super::*;

fn operand(format: MachineIntegerType, value: &SpecValue) -> Option<KernelTerm> {
    let (source, view) = value.machine()?;
    if source == format {
        return Some(view.with_machine_observation_type(format));
    }
    // Unsuffixed literals have type int32. Only literals the narrow format
    // holds are accepted, exactly as at the existing native input boundary.
    if source != MachineIntegerType::Int32 {
        return None;
    }
    let (MachineIntegerType::Int32, bits) =
        MachineOperandView::Shared(view).written_literal_bits()?
    else {
        return None;
    };
    let literal = crate::kernel::MachineIntegerConstant::from_term_bits(
        source.format(),
        u128::from(crate::kernel::constant_u32(bits)),
    );
    Some(KernelTerm::machine_word(
        format,
        literal.checked_convert(format.format())?.bits(),
    ))
}

pub(super) fn apply(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: &SpecValue,
    right: &SpecValue,
) -> Option<PreparedExpression> {
    if !crate::kernel::eval::is_narrow_format(format)
        || !matches!(
            op,
            MachineBinaryOp::Add
                | MachineBinaryOp::Subtract
                | MachineBinaryOp::Multiply
                | MachineBinaryOp::BitwiseAnd
                | MachineBinaryOp::BitwiseOr
                | MachineBinaryOp::BitwiseXor
        )
    {
        return None;
    }
    let left = operand(format, left)?;
    let right = operand(format, right)?;
    let value = if let (KernelTermNode::MachineLiteral(a), KernelTermNode::MachineLiteral(b)) =
        (left.node(), right.node())
        && let Some(bits) = a.logical_result(format, op, b)
    {
        KernelTerm::machine_word(format, bits)
    } else {
        KernelTerm::machine_binary_shared(format, op, [left, right])
    };
    // The annotation denotes modular narrow arithmetic, with no new domain.
    Some(PreparedExpression {
        value,
        obligations: Vec::new(),
    })
}

/// An annotated program shift uses the target's narrow modular operation and
/// a separate 32-bit count. The count keeps the producer used to evaluate it.
pub(super) fn execution_shift_left(
    format: MachineIntegerType,
    left: &SpecValue,
    count: &SpecValue,
) -> Option<KernelTerm> {
    if !crate::kernel::eval::is_narrow_format(format) {
        return None;
    }
    let left = operand(format, left)?;
    let written = match count {
        SpecValue::Native(value) => Some(value),
        SpecValue::Shared(root) => match root.written_argument() {
            Some(crate::kernel::program_argument!(value)) => Some(value),
            _ => None,
        },
    };
    let (count_format, count) = match written.map(ProgramValue::numeric_value) {
        Some(value @ (ProgramValue::Int32(_) | ProgramValue::UInt32(_))) => {
            value.written_integer_root()?
        }
        Some(_) => return None,
        None => count.machine()?,
    };
    if !matches!(
        count_format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    ) {
        return None;
    }
    let op = MachineBinaryOp::ShiftLeft;
    if let Some((written_format, bits)) = MachineOperandView::Shared(&left).written_literal_bits()
        && written_format == format
    {
        let count = MachineOperandView::Shared(count);
        let count_bits = count
            .written_literal_bits()
            .and_then(|(ty, n)| (ty == format).then_some(n))
            .or_else(|| {
                count
                    .written_word32()
                    .or_else(|| count.word32_constant())
                    .map(u128::from)
            });
        if let Some(result) = count_bits.and_then(|n| op.evaluate_narrow(format, bits, n)) {
            return Some(KernelTerm::machine_word(format, result));
        }
    }
    Some(KernelTerm::machine_binary_shared(
        format,
        op,
        [left, count.with_machine_observation_type(count_format)],
    ))
}

pub(in crate::kernel) fn not(format: MachineIntegerType, value: &SpecValue) -> Option<KernelTerm> {
    if !crate::kernel::eval::is_narrow_format(format) {
        return None;
    }
    let operand = operand(format, value)?;
    Some(
        if let KernelTermNode::MachineLiteral(literal) = operand.node()
            && let Some(value) = literal.constant_at(format)
        {
            KernelTerm::machine_word(format, !value.bits())
        } else {
            KernelTerm::machine_unary_shared(
                format,
                crate::kernel::MachineUnaryOp::BitwiseNot,
                operand,
            )
        },
    )
}
