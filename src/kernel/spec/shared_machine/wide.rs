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
    let destination = wide_spec::result_type(op, a, b)?;
    let left = left.observe(a)?;
    let right = right.observe(b)?;
    let (result, obligation) =
        wide_spec::result_and_domain(op, SpecDivision::of(budget), destination, left, right);
    let value = wide_spec::result_root(destination, &result);
    Some(PreparedExpression {
        value,
        obligations: obligation.into_iter().collect(),
    })
}
