//! Fact identity of a machine comparison, read without exporting operands.
//! Native narrow comparisons and their promoted spellings share this reading;
//! stored terms and the comparison's written direction remain unchanged.
use crate::kernel::WrittenMachineLeaf;
use crate::kernel::{
    CompareRelation, MachineCastSpelling as Encoding, MachineIntegerType,
    MachineOperandView as View,
};

#[derive(Clone, Copy)]
pub(crate) enum FactOperand<'a> {
    Term(View<'a>),
    Value(i128),
}
pub(crate) fn fact_operand_identity<'a>(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [View<'a>; 2],
) -> (MachineIntegerType, [FactOperand<'a>; 2]) {
    fact_operand_identity_with(format, relation, operands, View::word32_constant)
}

/// K6 reads a 32-bit equality at Int32 through one signedness cast per
/// side. K8 identifies promotions of two operands of one narrow format
/// at their source width. An in-range literal can stand for either side.
/// Written keys read only literals. Proof matching also folds closed
/// expressions. Neither changes the spelling retained by the condition.
pub(in crate::kernel) fn fact_operand_identity_with<'a>(
    format: MachineIntegerType,
    relation: CompareRelation,
    [mut left, mut right]: [View<'a>; 2],
    word32: impl Fn(View<'a>) -> Option<u32>,
) -> (MachineIntegerType, [FactOperand<'a>; 2]) {
    let format = relation.fact_format(format);
    if relation == CompareRelation::Equal && format.format().bits() == 32 {
        let peel = |term: View<'a>| match term.cast() {
            Some((Encoding::Generic, source, destination, operand))
                if crate::kernel::is_sign_cast32(source, destination) =>
            {
                operand
            }
            _ => term,
        };
        left = peel(left);
        right = peel(right);
    }
    let narrow_value = |term: View<'a>| match term
        .written_literal()
        .and_then(|literal| literal.constant_at(format))
    {
        Some(c) => c
            .to_i128()
            .map(FactOperand::Value)
            .unwrap_or(FactOperand::Term(term)),
        _ => FactOperand::Term(term),
    };
    if format.format().bits() < 32 {
        return (format, [narrow_value(left), narrow_value(right)]);
    }
    let widening = |term: View<'a>| match term.cast() {
        Some((Encoding::Generic, source, destination, operand))
            if crate::kernel::is_narrow_widening32(source, destination) =>
        {
            Some((source, operand))
        }
        _ => None,
    };
    if format == MachineIntegerType::Int32
        && let Some((source, _)) = widening(left).or_else(|| widening(right))
    {
        let bits = source.format().bits();
        let (low, high) = if source.format().is_signed() {
            (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
        } else {
            (0, (1i128 << bits) - 1)
        };
        let side = |term: View<'a>| -> Option<FactOperand<'a>> {
            let value = match term.written_leaf() {
                Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, bits)) => {
                    Some(i128::from(bits as u32 as i32))
                }
                Some(WrittenMachineLeaf::Literal(MachineIntegerType::UInt32, bits))
                    if relation == CompareRelation::Equal =>
                {
                    Some(i128::from(bits as u32 as i32))
                }
                _ => None,
            };
            if let Some(value) = value {
                return (low <= value && value <= high).then_some(FactOperand::Value(value));
            }
            widening(term)
                .filter(|(found, _)| *found == source)
                .map(|(_, operand)| FactOperand::Term(operand))
        };
        if let (Some(left), Some(right)) = (side(left), side(right)) {
            return (source, [left, right]);
        }
    }
    let side = |term: View<'a>| {
        // K6: either 32-bit literal spelling denotes the same word in an
        // equality. Read its signed identity value without
        // converting or exporting the surrounding operand.
        if relation == CompareRelation::Equal
            && format.format().bits() == 32
            && let Some(bits) = word32(term)
        {
            FactOperand::Value(i128::from(bits as i32))
        } else {
            FactOperand::Term(term)
        }
    };
    (format, [side(left), side(right)])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{MachineBinaryOp, test_terms as terms};

    #[test]
    fn written_equality_keeps_closed_arithmetic_while_fact_matching_reads_its_bits() {
        let operand = terms::machine_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            terms::int32_literal(2),
            terms::int32_literal(3),
        );
        let variable = terms::int32_variable(994713);
        let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Shared(&operand),
                crate::kernel::MachineOperandView::Shared(&variable),
            ],
        );
        let (format, relation, operands) = condition.producer_view().comparison().unwrap();
        let (format, [left, _]) =
            fact_operand_identity_with(format, relation, operands, View::written_word32);
        assert_eq!(format, MachineIntegerType::Int32);
        let FactOperand::Term(term) = left else {
            panic!("the comparison keeps its expression")
        };
        assert!(matches!(term, View::Shared(root) if root == &operand));
        let (format, [left, _]) = fact_operand_identity(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [&operand, &variable].map(View::Shared),
        );
        assert_eq!(format, MachineIntegerType::Int32);
        assert!(matches!(left, FactOperand::Value(5)));
    }
}
