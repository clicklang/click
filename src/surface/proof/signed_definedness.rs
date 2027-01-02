//! Smart closure of signed addition/subtraction definedness from selected
//! operand bounds. Both widths materialize intrinsic operand ranges, prove
//! the two ordinary bounds on the exact result with Integer composition,
//! and close the stated domain. Expansion retains those ordinary proofs.
//! Ambient selection uses the operand's constant-bound index; an explicit
//! using list supplies only its own bounds. No certificate rule participates.

use super::surface_synthesis::synthesize_surface_machine_operand_expression;
use super::*;
use crate::kernel::SignedDefinedWidth;
use crate::kernel::proof::arithmetic_special::{
    SignedDefinedOperation, exact_signed_equality_constant, signed_definedness_query,
    signed_width_constant_view,
};
use crate::kernel::{
    CompareRelation, KernelTerm, MachineBinaryOp, MachineIntegerType, MachineOperandView,
    machine_operand_syntax_cmp,
};

use super::smart_closures::{CitedPremise, Operand};

fn signed_format(width: SignedDefinedWidth) -> MachineIntegerType {
    match width {
        SignedDefinedWidth::Int32 => MachineIntegerType::Int32,
        SignedDefinedWidth::Int64 => MachineIntegerType::Int64,
    }
}

/// The two arithmetic strategies use the same observations and the same
/// result range. The operation determines its width before search starts.
pub(super) struct SignedSum {
    pub(super) format: MachineIntegerType,
    operands: [crate::kernel::machine_integer::comparison::ComparisonOperand; 2],
    spellings: [SyntaxTerm; 2],
    values: [Operand; 2],
    subtract: bool,
}

impl SignedSum {
    pub(super) fn operands(&self) -> [(MachineOperandView<'_>, &SyntaxTerm); 2] {
        std::array::from_fn(|i| (self.operands[i].written_operand_view(), &self.spellings[i]))
    }

    fn operand_bounds(&self) -> impl Iterator<Item = CitedPremise> + '_ {
        self.values
            .iter()
            .cloned()
            .flat_map(|v| v.range(self.format))
    }

    pub(super) fn result_bounds(self) -> [CitedPremise; 2] {
        let [left, right] = self.values;
        left.sum_or_difference(right, self.subtract)
            .range(self.format)
    }
}

impl<'a> Proof<'a> {
    fn synthesize_machine_term_here(&self, term: MachineOperandView<'_>) -> Option<SyntaxTerm> {
        match self.context.as_ref() {
            ProofContext::Pure(_) => None,
            ProofContext::FixedState(context) => synthesize_surface_machine_operand_expression(
                term,
                context.parameter_binding,
                context.fixed_state.state,
            ),
            ProofContext::Execution(_) => {
                let view = self.premise_fixed_state_view()?;
                synthesize_surface_machine_operand_expression(
                    term,
                    view.parameter_binding,
                    view.fixed_state.state,
                )
            }
        }
    }

    pub(in crate::surface::proof) fn signed_sum(&self) -> Option<SignedSum> {
        let ((width, operands, subtract), spellings) =
            self.signed_definedness_surface_operation()?;
        let format = signed_format(width);
        let observe =
            |i: usize| Operand::observe(operands[i].written_operand_view(), format, &spellings[i]);
        let values = [observe(0)?, observe(1)?];
        Some(SignedSum {
            format,
            operands,
            spellings,
            values,
            subtract,
        })
    }

    /// The goal's signed addition or subtraction domain, read from the
    /// kernel goal, and its two operands' spellings. A domain over operands
    /// with domains of their own is its one outermost operation. Each
    /// operand is raised as its producer wrote it, so a local holding that
    /// read names it.
    fn signed_definedness_surface_operation(
        &self,
    ) -> Option<(SignedDefinedOperation<'_>, [SyntaxTerm; 2])> {
        let goal = self.goal()?;
        let operation = signed_definedness_query(goal).or_else(|| {
            let mut outermost = outermost_overflow_conjuncts(goal);
            (outermost.len() == 1).then(|| outermost.remove(0))
        })?;
        let [left, right] = operation
            .1
            .each_ref()
            .map(|operand| self.machine_operand_spelling(operand.written_operand_view()));
        Some((operation, [left?, right?]))
    }
}

/// Spell one constant bound fact of `width` on `term` with `term`'s spelling
/// from the goal, in the fact's own orientation and polarity.
fn spell_signed_bound(
    width: SignedDefinedWidth,
    fact: &Proposition,
    term: MachineOperandView<'_>,
    surface: &SyntaxTerm,
) -> Option<SyntaxProposition> {
    let Proposition::ConditionIs(condition, value) = fact else {
        return None;
    };
    use crate::kernel::machine_integer::comparison::structural_boolean_comparison_view;
    let view = structural_boolean_comparison_view(condition.producer_view())?;
    let format = signed_format(width);
    if view.format != format
        && !(format == MachineIntegerType::Int32
            && view.format == MachineIntegerType::UInt32
            && view.relation == CompareRelation::Equal)
    {
        return None;
    }
    let operator = ComparisonOperator::from(view.relation);
    let expected = term.try_retain(format)?;
    let side = |side: crate::kernel::MachineOperandView<'_>| {
        if side.retain(format) == expected {
            Some(surface.clone())
        } else {
            let number = match width {
                SignedDefinedWidth::Int32 => {
                    side.word32_constant().map(|bits| i64::from(bits as i32))
                }
                SignedDefinedWidth::Int64 => side.int64_constant(),
            };
            number.map(|value| match width {
                SignedDefinedWidth::Int32 => SyntaxTerm::signed_literal(value),
                SignedDefinedWidth::Int64 => SyntaxTerm::ProgramExpression(
                    ProgramExpression::value(ProgramValue::int64_literal(value)),
                ),
            })
        }
    };
    let [left, right] = view
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    let comparison = SyntaxProposition::Comparison {
        left: side(left)?,
        operator,
        right: side(right)?,
    };
    Some(if *value != view.negated {
        comparison
    } else {
        SyntaxProposition::Not(Box::new(comparison))
    })
}

/// `term` with each summand of its sums and differences that `constant`
/// fixes to zero removed, or `None` when no summand is removed.
fn substitute_constant_summands(
    width: SignedDefinedWidth,
    term: MachineOperandView<'_>,
    constant: &dyn Fn(MachineOperandView<'_>) -> Option<i64>,
) -> Option<KernelTerm> {
    use MachineBinaryOp::{Add, Subtract};
    let (format @ MachineIntegerType::Int32, operator @ (Add | Subtract), [left, right]) =
        term.binary()?
    else {
        return None;
    };
    let zero = |summand| {
        signed_width_constant_view(width, summand).is_none() && constant(summand) == Some(0)
    };
    let retain = |operand| KernelTerm::written_machine_operand_view(format, operand);
    if operator == Add && zero(left) {
        return Some(
            substitute_constant_summands(width, right, constant).unwrap_or_else(|| retain(right)),
        );
    }
    if zero(right) {
        return Some(
            substitute_constant_summands(width, left, constant).unwrap_or_else(|| retain(left)),
        );
    }
    let new_left = substitute_constant_summands(width, left, constant);
    let new_right = if operator == Add {
        substitute_constant_summands(width, right, constant)
    } else {
        None
    };
    (new_left.is_some() || new_right.is_some()).then(|| {
        KernelTerm::machine_binary_shared(
            format,
            operator,
            [
                new_left.unwrap_or_else(|| retain(left)),
                new_right.unwrap_or_else(|| retain(right)),
            ],
        )
    })
}

/// The overflow conjuncts of a definedness conjunction whose operation is
/// not itself an operand of another conjunct: the candidates for the
/// written expression's outermost operation.
fn outermost_overflow_conjuncts(goal: &Proposition) -> Vec<SignedDefinedOperation<'_>> {
    fn collect<'a>(proposition: &'a Proposition, out: &mut Vec<SignedDefinedOperation<'a>>) {
        if let Some(operation) = signed_definedness_query(proposition) {
            out.push(operation);
        } else if let Proposition::And(left, right) = proposition {
            collect(left, out);
            collect(right, out);
        }
    }
    let Proposition::And(_, _) = goal else {
        return Vec::new();
    };
    let mut conjuncts = Vec::new();
    collect(goal, &mut conjuncts);
    conjuncts
        .iter()
        .filter(|(width, [left, right], subtract)| {
            let expected = if *subtract {
                MachineBinaryOp::Subtract
            } else {
                MachineBinaryOp::Add
            };
            !conjuncts.iter().any(|(_, operands, _)| {
                operands.iter().any(|operand| {
                    let Some((format, operator, [a, b])) = operand.operand_view().binary() else {
                        return false;
                    };
                    format == signed_format(*width)
                        && operator == expected
                        && machine_operand_syntax_cmp(a, left.operand_view()).is_eq()
                        && machine_operand_syntax_cmp(b, right.operand_view()).is_eq()
                })
            })
        })
        .cloned()
        .collect()
}

mod search;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_summand_substitution_keeps_written_operands_cold() {
        use crate::kernel::{KernelTermExport, KernelType, Variable};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable =
            |id| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id));
        let zero = variable(3_121_381);
        let left = variable(3_121_382);
        let right = variable(3_121_383);
        let build = |operator, a, b| KernelTerm::machine_binary_shared(format, operator, [a, b]);
        let sum = build(MachineBinaryOp::Add, zero.clone(), left.clone());
        let difference = build(MachineBinaryOp::Subtract, sum, right.clone());
        let substitute = |root| {
            substitute_constant_summands(
                SignedDefinedWidth::Int32,
                MachineOperandView::Shared(root),
                &|view| {
                    (view.variable() == MachineOperandView::Shared(&zero).variable()).then_some(0)
                },
            )
        };
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            substitute(&difference),
            Some(build(MachineBinaryOp::Subtract, left.clone(), right))
        );
        assert_eq!(
            substitute(&build(MachineBinaryOp::Subtract, zero.clone(), left)),
            None
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
