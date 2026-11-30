//! Smart closure of signed addition/subtraction definedness from selected
//! operand bounds. Both widths materialize intrinsic operand ranges, prove
//! the two ordinary bounds on the exact result with Integer composition,
//! and close the stated domain. Expansion retains those ordinary proofs.
//! Ambient selection uses the operand's constant-bound index; an explicit
//! using list supplies only its own bounds. No certificate rule participates.

use super::surface_synthesis::synthesize_surface_machine_expression;
use super::*;
use crate::kernel::SignedDefinedWidth;
use crate::kernel::binary_node;
use crate::kernel::binary_term;
use crate::kernel::proof::arithmetic_special::{
    signed_definedness_operands, signed_width_constant,
};
use crate::kernel::{CompareRelation, MachineIntegerType};

impl<'a> Proof<'a> {
    fn synthesize_machine_term_here(&self, term: &OldMachineTerm) -> Option<SyntaxTerm> {
        match self.context.as_ref() {
            ProofContext::Pure(_) => None,
            ProofContext::FixedState(context) => synthesize_surface_machine_expression(
                term,
                context.parameter_binding,
                context.fixed_state.state,
            ),
            ProofContext::Execution(_) => {
                let view = self.premise_fixed_state_view()?;
                synthesize_surface_machine_expression(
                    term,
                    view.parameter_binding,
                    view.fixed_state.state,
                )
            }
        }
    }

    fn signed_definedness_surface_operands(&self) -> Option<(&SyntaxTerm, &SyntaxTerm)> {
        let SyntaxProposition::Defined { expression } = self.surface_goal()? else {
            return None;
        };
        match expression {
            SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) => {
                Some((left.as_ref(), right.as_ref()))
            }
            _ => None,
        }
    }
}

/// Spell one constant bound fact of `width` on `term` with `term`'s spelling
/// from the goal, in the fact's own orientation and polarity.
fn spell_signed_bound(
    width: SignedDefinedWidth,
    fact: &Proposition,
    term: &OldMachineTerm,
    surface: &SyntaxTerm,
) -> Option<SyntaxProposition> {
    let Proposition::ConditionIs(condition, value) = fact else {
        return None;
    };
    use crate::kernel::machine_integer::comparison::structural_boolean_comparison_view;
    let view = structural_boolean_comparison_view(condition.producer_view())?;
    let format = match width {
        SignedDefinedWidth::Int32 => MachineIntegerType::Int32,
        SignedDefinedWidth::Int64 => MachineIntegerType::Int64,
    };
    if view.format != format
        && !(format == MachineIntegerType::Int32
            && view.format == MachineIntegerType::UInt32
            && view.relation == CompareRelation::Equal)
    {
        return None;
    }
    let operator = match view.relation {
        CompareRelation::Equal => ComparisonOperator::Equal,
        CompareRelation::LessThan => ComparisonOperator::LessThan,
        CompareRelation::LessEqual => ComparisonOperator::LessEqual,
        CompareRelation::GreaterThan => ComparisonOperator::GreaterThan,
        CompareRelation::GreaterEqual => ComparisonOperator::GreaterEqual,
    };
    let expected = crate::kernel::SharedMachineIntegerTerm::intern(format, term.clone());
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
                SignedDefinedWidth::Int32 => signed_literal(value),
                SignedDefinedWidth::Int64 => {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Value(ProgramValue::Int64(
                        OldMachineTerm::int64_constant(value),
                    )))
                }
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

fn signed_literal(value: i64) -> SyntaxTerm {
    let magnitude = SyntaxTerm::IntegerLiteral(value.unsigned_abs().to_string());
    if value < 0 {
        SyntaxTerm::Negate(Box::new(magnitude))
    } else {
        magnitude
    }
}

/// The constant an exact equality fact of `width` fixes `term` to.
fn exact_constant_of(
    width: SignedDefinedWidth,
    fact: &Proposition,
    term: &OldMachineTerm,
) -> Option<i64> {
    let Some((
        OldConditionTerm::Compare {
            format: MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            relation: CompareRelation::Equal,
            left,
            right,
        }
        | OldConditionTerm::Compare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            left,
            right,
        },
        true,
    )) = fact.old_condition()
    else {
        return None;
    };
    if left.as_ref() == term {
        signed_width_constant(width, right)
    } else if right.as_ref() == term {
        signed_width_constant(width, left)
    } else {
        None
    }
}

/// `term` with each summand of its sums and differences that `constant`
/// fixes to zero removed, or `None` when no summand is removed.
fn substitute_constant_summands(
    width: SignedDefinedWidth,
    term: &OldMachineTerm,
    constant: &dyn Fn(&OldMachineTerm) -> Option<i64>,
) -> Option<OldMachineTerm> {
    let zero = |summand: &OldMachineTerm| {
        signed_width_constant(width, summand).is_none() && constant(summand) == Some(0)
    };
    match term {
        binary_term!(Int32, Add, left, right) => {
            if zero(left) {
                return Some(
                    substitute_constant_summands(width, right, constant)
                        .unwrap_or_else(|| right.as_ref().clone()),
                );
            }
            if zero(right) {
                return Some(
                    substitute_constant_summands(width, left, constant)
                        .unwrap_or_else(|| left.as_ref().clone()),
                );
            }
            let new_left = substitute_constant_summands(width, left, constant);
            let new_right = substitute_constant_summands(width, right, constant);
            (new_left.is_some() || new_right.is_some()).then(|| {
                binary_node!(
                    Int32,
                    Add,
                    Box::new(new_left.unwrap_or_else(|| left.as_ref().clone())),
                    Box::new(new_right.unwrap_or_else(|| right.as_ref().clone())),
                )
            })
        }
        binary_term!(Int32, Subtract, left, right) => {
            if zero(right) {
                return Some(
                    substitute_constant_summands(width, left, constant)
                        .unwrap_or_else(|| left.as_ref().clone()),
                );
            }
            let new_left = substitute_constant_summands(width, left, constant)?;
            Some(binary_node!(
                Int32,
                Subtract,
                Box::new(new_left),
                right.clone()
            ))
        }
        _ => None,
    }
}

/// The overflow conjuncts of a definedness conjunction whose operation is
/// not itself an operand of another conjunct: the candidates for the
/// written expression's outermost operation.
fn outermost_overflow_conjuncts(
    goal: &Proposition,
) -> Vec<(SignedDefinedWidth, &OldMachineTerm, &OldMachineTerm)> {
    fn collect<'a>(
        proposition: &'a Proposition,
        out: &mut Vec<(
            SignedDefinedWidth,
            &'a OldMachineTerm,
            &'a OldMachineTerm,
            bool,
        )>,
    ) {
        match proposition {
            Proposition::And(left, right) => {
                collect(left, out);
                collect(right, out);
            }
            other => out.extend(signed_definedness_operands(other)),
        }
    }
    let Proposition::And(_, _) = goal else {
        return Vec::new();
    };
    let mut conjuncts = Vec::new();
    collect(goal, &mut conjuncts);
    let operation = |left: &OldMachineTerm, right: &OldMachineTerm, subtract: bool| {
        let (left, right) = (Box::new(left.clone()), Box::new(right.clone()));
        if subtract {
            binary_node!(Int32, Subtract, left, right)
        } else {
            binary_node!(Int32, Add, left, right)
        }
    };
    conjuncts
        .iter()
        .filter(|(_, left, right, subtract)| {
            let term = operation(left, right, *subtract);
            !conjuncts.iter().any(|(_, other_left, other_right, _)| {
                **other_left == term || **other_right == term
            })
        })
        .map(|(width, left, right, _)| (*width, *left, *right))
        .collect()
}

mod search;
