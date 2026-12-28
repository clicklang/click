//! The supported 128-bit logical operators retain their mathematical source
//! and domain. Operand equalities cannot replace that source during lowering.
use super::*;
use crate::kernel::machine_integer::wide_spec;

pub(super) fn apply(
    op: MachineBinaryOp,
    a: MachineIntegerType,
    left: MachineOperandView<'_>,
    b: MachineIntegerType,
    right: MachineOperandView<'_>,
    budget: &SpecEvaluation<'_>,
) -> Option<PreparedExpression> {
    let (value, obligation) =
        wide_spec::apply(op, SpecDivision::of(budget), (a, left), (b, right))?;
    Some(PreparedExpression {
        value,
        obligations: obligation.into_iter().collect(),
    })
}
