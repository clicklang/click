//! Expand signed interval plans into ordinary facts and Integer laws.
//! The plan supplies topology and endpoints, never semantic authority.
use super::super::wide_arithmetic::to_integer;
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;
use crate::kernel::{IntegerNode, KernelIntegerOperator as IntOp, SharedIntegerTerm};
use integer_composition::{integer_law, less_equal, literal, relation};

/// Whether two terms read as the same value under their observations' value
/// relations (rule W), as native `value_read` equality compared them.
fn same_reading(left: &SharedIntegerTerm, right: &SharedIntegerTerm) -> bool {
    left.value_reading_or_self()
        .same_node(&right.value_reading_or_self())
}

/// Results of earlier plan nodes. Only a previously selected premise or
/// the exact claim of a joined `have` can supply a citation here.
enum Value {
    Claim(CitedPremise),
    Interval {
        term: SyntaxTerm,
        bounds: [CitedPremise; 2],
        lower_endpoint: i64,
    },
    /// A sum used only to read one atom's bound: its consumer cites the
    /// sum's own inputs, so the sum itself is never stated.
    Inputs(Vec<CitedPremise>),
}
impl Value {
    fn facts(&self) -> &[CitedPremise] {
        match self {
            Self::Claim(p) => std::slice::from_ref(p),
            Self::Inputs(facts) => facts,
            Self::Interval { bounds, .. } => bounds,
        }
    }
    fn term(&self) -> Option<SyntaxTerm> {
        if let Self::Interval { term, .. } = self {
            Some(term.clone())
        } else {
            None
        }
    }
}
/// Direct access to the word the planner measured. Extraction and emissions
/// share the same node indices and never reconstruct a root from its spelling.
fn interval_root(node: &SignedArithmeticNode) -> Option<&crate::kernel::KernelTerm> {
    use SignedArithmeticNode::*;
    match node {
        IntervalAtom { term, .. }
        | IntervalFromAffine { term, .. }
        | IntervalFromAffineDirect { term, .. }
        | IntervalIntersect { term, .. }
        | IntervalAdd { term, .. }
        | IntervalAddBounded { term, .. }
        | IntervalSubtract { term, .. }
        | IntervalMultiply { term, .. }
        | IntervalRemainderAdd { term, .. }
        | IntervalRemainder { term, .. }
        | IntervalShiftLeft { term, .. }
        | IntervalArithmeticShiftRight { term, .. }
        | IntervalBitwiseAnd { term, .. }
        | IntervalNarrowedCast { term, .. } => Some(term),
        _ => None,
    }
}

/// An implicit span can introduce a scalar goal without a written comparison.
/// Name the two checked operands for the certificate in that case.
fn signed_target(
    operands: &mut ArithmeticOperands<'_, '_>,
    goal: &Proposition,
    surface: &SyntaxProposition,
) -> Option<CitedPremise> {
    let spelling =
        if integer_surface_ordered_parts(&surface_comparison_with_anchored_operands(surface))
            .is_some()
        {
            surface.clone()
        } else {
            let Proposition::ConditionIs(condition, true) = goal else {
                return None;
            };
            let view =
                crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                    condition.producer_view(),
                )?;
            if view.negated || view.relation != crate::kernel::CompareRelation::LessEqual {
                return None;
            }
            let native = |term| SyntaxTerm::CUnary {
                operand: Box::new(term),
                op: CUnaryOp::Cast(CastShape::new(
                    view.format.program_type(),
                    crate::kernel::IntegerCastMode::CConversion,
                )),
            };
            let [a, b] = view
                .operands
                .each_ref()
                .map(|operand| operand.operand_view().retain(view.format));
            SyntaxProposition::Comparison {
                left: native(operands.signed(a.producer())?),
                operator: ComparisonOperator::LessEqual,
                right: native(operands.signed(b.producer())?),
            }
        };
    Some(CitedPremise {
        kernel: goal.clone(),
        spelling,
    })
}

/// The signed planner represents a strict bound as left + 1 <= right.
/// Perform this conversion on the typed operands before scaling or adding
/// two strict bounds. Both the proposition and the emitted text follow it.
fn non_strict(mut p: integer_composition::Comparison) -> integer_composition::Comparison {
    if p.operator == Op::LessThan {
        p.left = integer_composition::add(p.left, literal(&BigInt::from(1)));
        p.operator = Op::LessEqual;
    }
    p
}

fn constant_fact(claim: &SignedArithmeticClaim) -> Option<CitedPremise> {
    if !claim.terms.is_empty() {
        return None;
    }
    let operator = match claim.relation {
        SignedArithmeticRelation::LessEqual => Op::LessEqual,
        SignedArithmeticRelation::Equal => Op::Equal,
        SignedArithmeticRelation::Disequal => Op::NotEqual,
    };
    Some(relation(
        &literal(&claim.constant),
        operator,
        &literal(&BigInt::zero()),
    ))
}

fn affine_sum(
    mut a: integer_composition::Comparison,
    mut b: integer_composition::Comparison,
    result: &SignedArithmeticClaim,
) -> Option<CitedPremise> {
    // Keep chains at their two endpoints. Equal kernel operands can have
    // different names or refer to the same read through different aliases.
    let strict = a.operator == Op::LessThan || b.operator == Op::LessThan;
    if strict || (a.operator == Op::LessEqual && b.operator == Op::LessEqual) {
        let op = if strict { Op::LessThan } else { Op::LessEqual };
        if a.right.term.same_node(&b.left.term) {
            return Some(relation(&a.left, op, &b.right));
        }
        if b.right.term.same_node(&a.left.term) {
            return Some(relation(&b.left, op, &a.right));
        }
    }
    if result.terms.is_empty() {
        return constant_fact(result);
    }
    if a.operator == Op::LessThan && b.operator == Op::LessThan {
        a = non_strict(a);
        b = non_strict(b);
    }
    let operator = if a.operator == b.operator {
        a.operator
    } else if strict {
        Op::LessThan
    } else if a.operator == Op::Equal {
        b.operator
    } else if b.operator == Op::Equal {
        a.operator
    } else {
        return None;
    };
    Some(
        integer_composition::Comparison {
            left: integer_composition::add(a.left, b.left),
            operator,
            right: integer_composition::add(a.right, b.right),
        }
        .cited(),
    )
}

/// Describe an intermediate statement from already checked operands.
/// The ordinary proof below must establish this claim independently of
/// the planner's proposed result.
fn affine_fact(
    node: &SignedArithmeticNode,
    values: &[Value],
    operands: &mut ArithmeticOperands<'_, '_>,
    target: Option<&CitedPremise>,
) -> Option<CitedPremise> {
    use SignedArithmeticNode::*;
    use integer_composition::{Comparison, multiply};
    let source = |index: usize| {
        let Value::Claim(fact) = values.get(index)? else {
            return None;
        };
        Some(fact)
    };
    let comparison = |index| Comparison::of_fact(source(index)?);
    match node {
        Premise { .. } | DefinedPremise { .. } => None,
        Trivial { result } => constant_fact(result),
        Int32Range { result } => {
            let (atom, coefficient) = result.terms.iter().next()?;
            let root = crate::kernel::KernelTerm::variable(
                crate::kernel::KernelType::Program(crate::kernel::ProgramType::Int32),
                atom.as_variable()?,
            );
            let value = MachineOperandView::Shared(&root)
                .observe(MachineIntegerType::Int32)?
                .into();
            let atom = operands.get(&value)?;
            Some(if coefficient.is_positive() {
                less_equal(atom, &literal(&BigInt::from(i32::MAX)))
            } else {
                less_equal(&literal(&BigInt::from(i32::MIN)), atom)
            })
        }
        Scale {
            source: index,
            coefficient,
            result,
        } => {
            if coefficient.is_one() {
                return Some(source(*index)?.clone());
            }
            let Some(c) = comparison(*index).map(non_strict) else {
                return constant_fact(result);
            };
            if coefficient.is_negative() && c.operator != Op::Equal {
                return None;
            }
            let factor = literal(coefficient);
            Some(
                Comparison {
                    left: multiply(factor.clone(), c.left),
                    operator: c.operator,
                    right: multiply(factor, c.right),
                }
                .cited(),
            )
        }
        Add {
            left,
            right,
            result,
        } => {
            // The terminal arithmetic obligation already has a checked
            // comparison. This also covers weakening and implicit spans.
            if let Some(goal) = target {
                return Some(goal.clone());
            }
            affine_sum(comparison(*left)?, comparison(*right)?, result)
        }
        EqualityToLessEqual {
            source, reverse, ..
        } => {
            let eq = comparison(*source)?;
            if eq.operator != Op::Equal {
                return None;
            }
            Some(if *reverse {
                less_equal(&eq.right, &eq.left)
            } else {
                less_equal(&eq.left, &eq.right)
            })
        }
        EqualityFromBounds {
            lower,
            upper,
            result,
        } => {
            // The two directions can have different presentations. For
            // example, 0 < x proves the lower direction of x == 1. The
            // conclusion already has both typed endpoints. Prove that
            // claim from the two selected bounds, as for a terminal sum.
            if let Some(goal) = target {
                return Some(goal.clone());
            }
            if let Some(claim) = constant_fact(result) {
                return Some(claim);
            }
            let a = comparison(*lower).map(non_strict)?;
            let b = comparison(*upper).map(non_strict)?;
            if a.operator != Op::LessEqual || b.operator != Op::LessEqual {
                return None;
            }
            Some(relation(&a.left, Op::Equal, &a.right))
        }
        StrictFromDisequal { bound, .. } => {
            let bound = comparison(*bound)?;
            (bound.operator == Op::LessEqual)
                .then(|| relation(&bound.left, Op::LessThan, &bound.right))
        }
        AffinePremise { source, .. } => Some(comparison(*source)?.cited()),
        IntervalCompare { result, .. } => Some(CitedPremise {
            kernel: result.clone(),
            spelling: target?.spelling.clone(),
        }),
        AffineConclusion { result, .. } | AffineConclusionWithEvidence { result, .. } => {
            let spelling = match target?.spelling.clone() {
                SyntaxProposition::Comparison {
                    left,
                    operator,
                    right,
                } if crate::kernel::proof::signed_arithmetic::signed_arithmetic_claim(result)
                    .is_some_and(|c| !c.terms.is_empty()) =>
                {
                    SyntaxProposition::Comparison {
                        left: native_observation(left),
                        operator,
                        right: native_observation(right),
                    }
                }
                spelling => spelling,
            };
            Some(CitedPremise {
                kernel: result.clone(),
                spelling,
            })
        }
        _ => None,
    }
}

/// The earlier nodes a signed plan node reads.
fn node_refs(node: &SignedArithmeticNode) -> Vec<usize> {
    use SignedArithmeticNode::*;
    match node {
        Premise { .. }
        | DefinedPremise { .. }
        | Trivial { .. }
        | Int32Range { .. }
        | IntervalAtom { .. } => Vec::new(),
        Scale { source, .. }
        | EqualityToLessEqual { source, .. }
        | IntervalFromAffine { source, .. }
        | IntervalFromAffineDirect { source, .. } => vec![*source],
        Add { left, right, .. }
        | IntervalIntersect { left, right, .. }
        | IntervalAddBounded { left, right, .. }
        | IntervalCompare { left, right, .. } => vec![*left, *right],
        EqualityFromBounds { lower, upper, .. } => vec![*lower, *upper],
        StrictFromDisequal {
            bound, disequal, ..
        } => vec![*bound, *disequal],
        IntervalAdd {
            left,
            right,
            defined,
            ..
        }
        | IntervalSubtract {
            left,
            right,
            defined,
            ..
        }
        | IntervalMultiply {
            left,
            right,
            defined,
            ..
        } => vec![*left, *right, *defined],
        IntervalRemainderAdd {
            operand, remainder, ..
        } => vec![*operand, *remainder],
        IntervalRemainder {
            operand, defined, ..
        }
        | IntervalShiftLeft {
            operand, defined, ..
        } => vec![*operand, *defined],
        IntervalArithmeticShiftRight { operand, .. }
        | IntervalBitwiseAnd { operand, .. }
        | IntervalNarrowedCast { operand, .. } => vec![*operand],
        AffinePremise {
            source,
            left_evidence,
            right_evidence,
            ..
        }
        | AffineConclusionWithEvidence {
            source,
            left_evidence,
            right_evidence,
            ..
        } => vec![*source, *left_evidence, *right_evidence],
        AffineConclusion {
            source, evidence, ..
        } => vec![*source, *evidence],
    }
}

/// The `Add` nodes read only by interval extraction. Such a sum need not be
/// stated: the extraction proves its endpoint from the sum's inputs.
fn extraction_only_sums(certificate: &SignedArithmeticPlan) -> Vec<bool> {
    let nodes = &certificate.nodes;
    let mut extracted = vec![false; nodes.len()];
    let mut other = vec![false; nodes.len()];
    other[certificate.conclusion] = true;
    for node in nodes {
        crate::instrumentation::record_deterministic_work(1);
        let extraction = matches!(
            node,
            SignedArithmeticNode::IntervalFromAffine { .. }
                | SignedArithmeticNode::IntervalFromAffineDirect { .. }
        );
        for index in node_refs(node) {
            if extraction {
                extracted[index] = true;
            } else {
                other[index] = true;
            }
        }
    }
    nodes
        .iter()
        .enumerate()
        .map(|(index, node)| {
            matches!(node, SignedArithmeticNode::Add { .. }) && extracted[index] && !other[index]
        })
        .collect()
}

fn number(n: i64) -> SyntaxTerm {
    surface_signed_integer_literal(&BigInt::from(n))
}
fn le(a: SyntaxTerm, b: SyntaxTerm) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: a,
        operator: ComparisonOperator::LessEqual,
        right: b,
    }
}
fn eq(a: SyntaxTerm, b: SyntaxTerm) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: a,
        operator: ComparisonOperator::Equal,
        right: b,
    }
}
fn observed(term: &SyntaxTerm) -> SyntaxTerm {
    to_integer(&native_int32_split_operand(term.clone()))
}

/// Keep each equality paired with the kernel claim checked by the
/// preceding step, including if it was already a fact.
fn prove_rewritten_claim<'a>(
    proof: &Proof<'a>,
    claim: CitedPremise,
    identities: &[&CitedPremise],
) -> Result<(Proof<'a>, CitedPremise), ClickError> {
    let mut scope = proof
        .driver()
        .open_have_kernel(claim.kernel, claim.spelling)?;
    for identity in identities {
        scope = scope.driver().apply_cited_rewrite(identity)?;
    }
    scope
        .driver()
        .apply_step(ProofStep::CloseByFact)?
        .join_cited()
}

/// History and memory reads keep the selected compatibility adapter while
/// scalar arithmetic is migrated independently of read/state transport.
pub(super) fn has_retained_read_source(proposition: &SyntaxProposition) -> bool {
    let expressions = match proposition {
        SyntaxProposition::Comparison { left, right, .. } => vec![left, right],
        SyntaxProposition::Defined { expression } => vec![expression],
        SyntaxProposition::And(a, b) | SyntaxProposition::Or(a, b) => {
            return has_retained_read_source(a) || has_retained_read_source(b);
        }
        SyntaxProposition::Not(p) => return has_retained_read_source(p),
        SyntaxProposition::At { .. } => return true,
        _ => return false,
    };
    let mut found = false;
    for expression in expressions {
        super::super::fixed_state_proofs::conversion_conditions::walk_written_expressions(
            expression,
            &mut |part| {
                found |= matches!(
                    part,
                    SyntaxTerm::At { .. }
                        | SyntaxTerm::Old(_)
                        | SyntaxTerm::Field { .. }
                        | SyntaxTerm::Index(..)
                        | SyntaxTerm::ArrayIndex { .. }
                        | SyntaxTerm::ProgramExpression(
                            ProgramExpression::Load(_) | ProgramExpression::TypedLoad { .. }
                        )
                );
            },
        );
    }
    found
}

/// Result range and native observation bridge for signed int32 addition or subtraction.
pub(super) fn is_int32_add_sub_obligation(goal: &Proposition) -> bool {
    let operation = |term: &SharedIntegerTerm| {
        let (op, a, b) = match term.node() {
            IntegerNode::Binary(IntOp::Add, a, b) => (MachineBinaryOp::Add, a, b),
            IntegerNode::Binary(IntOp::Subtract, a, b) => (MachineBinaryOp::Subtract, a, b),
            _ => return None,
        };
        [a, b]
            .iter()
            .all(|operand| match operand.node() {
                IntegerNode::Machine(value) => value.ty() == MachineIntegerType::Int32,
                IntegerNode::Constant(_) => true,
                _ => false,
            })
            .then_some(op)
    };
    let observation = |native: &SharedIntegerTerm, exact: &SharedIntegerTerm| {
        native.machine().is_some_and(|value| {
            value.ty() == MachineIntegerType::Int32
                && matches!(value.operand_view().binary(),
                    Some((MachineIntegerType::Int32, op, _)) if operation(exact) == Some(op))
        })
    };
    let Some((operator, [left, right], true)) = &goal.written_integer_comparison() else {
        return false;
    };
    let at_limit = |endpoint: &SharedIntegerTerm, limit: i32| {
        endpoint
            .as_constant()
            .is_some_and(|n| n == &BigInt::from(limit))
    };
    let (left, right) = match operator {
        Op::LessEqual => (left, right),
        Op::GreaterEqual => (right, left),
        Op::Equal => {
            return observation(left, right) || observation(right, left);
        }
        _ => return false,
    };
    (at_limit(left, i32::MIN) && operation(right).is_some())
        || (operation(left).is_some() && at_limit(right, i32::MAX))
}

/// The observation format and the side naming its exact Integer value.
fn bounded_observation_shape(
    goal: &Proposition,
) -> Option<(
    crate::kernel::MachineIntegerType,
    bool,
    crate::kernel::SharedIntegerTerm,
)> {
    use crate::kernel::IntegerTerm;
    use crate::kernel::machine_integer::{conversion, identity};
    let Some((crate::kernel::IntegerComparisonOperator::Equal, [a, b], true)) =
        goal.written_integer_comparison()
    else {
        return None;
    };
    // The machine helpers act only on observations, so each side enters
    // them as its observation; a side that is not one gives no format.
    let observation = |term: &SharedIntegerTerm| term.machine().map(IntegerTerm::Machine);
    for (observed, exact, exact_on_left) in [(&a, &b, false), (&b, &a, true)] {
        let product = matches!(exact.node(), IntegerNode::Binary(IntOp::Multiply, ..));
        let native = observation(observed);
        let format = product
            .then(|| identity::explicit_mathematical(native.as_ref()?))
            .flatten()
            .filter(|(_, value)| {
                identity::same_exact_value_shared(&SharedIntegerTerm::from(value.clone()), exact)
            })
            .map(|(ty, _)| ty)
            .or_else(|| conversion::cast(native.as_ref()?, &observation(exact)?))
            .or_else(|| {
                conversion::integer_conversion(native.as_ref()?)
                    .filter(|(operand, _)| operand == exact)
                    .map(|(_, ty)| ty)
            });
        if let Some(format) = format {
            return Some((format, exact_on_left, exact.clone()));
        }
    }
    None
}

/// View an Integer order as lower endpoint, upper endpoint, and strictness.
fn integer_order(
    proposition: &Proposition,
) -> Option<(
    crate::kernel::SharedIntegerTerm,
    crate::kernel::SharedIntegerTerm,
    bool,
)> {
    let (operator, operands, true) = proposition.written_integer_comparison()? else {
        return None;
    };
    use crate::kernel::machine_integer::{Relation, comparison::order_integer_operands};
    let (relation, left, right) = order_integer_operands(operator, operands, true);
    match relation {
        Relation::Less | Relation::LessEqual => Some((left, right, relation == Relation::Less)),
        _ => None,
    }
}

/// Remove a written unsigned conversion only when the kernel still has
/// the corresponding operand. A cast to the existing type cannot make
/// progress and must not ask deduction for this same goal recursively.
fn uncast_uint32_order(
    proof: &Proof<'_>,
    goal: &Proposition,
) -> Option<(CitedPremise, Vec<CitedPremise>)> {
    let Proposition::ConditionIs(condition, truth) = goal else {
        return None;
    };
    let comparison =
        crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
            condition.producer_view(),
        )?;
    if comparison.format != MachineIntegerType::UInt32 {
        return None;
    }
    let written = proof.goal_spelling()?;
    let SyntaxProposition::Comparison { left, right, .. } = &written else {
        return None;
    };
    let SyntaxProposition::Comparison {
        left: observed_left,
        right: observed_right,
        ..
    } = observed_native_surface_comparison(goal, &written)
    else {
        return None;
    };
    let mut casts = Vec::new();
    let mut operand = |expression: &SyntaxTerm, spelling, value: MachineOperandView<'_>| {
        let observed = Operand {
            term: value.observe(MachineIntegerType::UInt32)?.into(),
            surface: spelling,
        };
        let source = match expression {
            SyntaxTerm::CUnary {
                operand,
                op:
                    CUnaryOp::Cast(CastShape {
                        target_type: crate::kernel::ProgramType::UInt32,
                        ..
                    }),
            } => operand.as_ref().clone(),
            SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
                expression,
                target_type: crate::kernel::ProgramType::UInt32,
                ..
            }) => SyntaxTerm::ProgramExpression(expression.as_ref().clone()),
            _ => return Some(observed),
        };
        let Some((_, from, MachineIntegerType::UInt32, inner)) = value.cast() else {
            return Some(observed);
        };
        let exact = Operand {
            term: inner.observe(from)?.into(),
            surface: to_integer(&source),
        };
        if !same_reading(&observed.term, &exact.term) {
            casts.push(relation(&observed, Op::Equal, &exact));
        }
        Some(exact)
    };
    let a = operand(
        left,
        observed_left,
        comparison.operands[0].written_operand_view(),
    )?;
    let b = operand(
        right,
        observed_right,
        comparison.operands[1].written_operand_view(),
    )?;
    if casts.is_empty() {
        return None;
    }
    let op = match (comparison.relation, *truth != comparison.negated) {
        (CompareRelation::Equal, true) => Op::Equal,
        (CompareRelation::Equal, false) => Op::NotEqual,
        (CompareRelation::LessThan, true) | (CompareRelation::GreaterEqual, false) => Op::LessThan,
        (CompareRelation::LessEqual, true) | (CompareRelation::GreaterThan, false) => Op::LessEqual,
        (CompareRelation::GreaterThan, true) | (CompareRelation::LessEqual, false) => {
            Op::GreaterThan
        }
        (CompareRelation::GreaterEqual, true) | (CompareRelation::LessThan, false) => {
            Op::GreaterEqual
        }
    };
    let order = relation(&a, op, &b);
    (&order.kernel != goal).then_some((order, casts))
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Carry one checked native order to an exact Integer endpoint. A change
    /// in strictness needs an explicit discreteness law. Keep the value at the
    /// cited read's exact state.
    pub(in crate::surface::proof) fn try_native_integer_bound(
        input: &Proof<'a>,
        source: &Proposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_native_integer_bound");
        let goal_spelling = input.goal_spelling();
        let (Some(goal), Some(written)) = (input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        // A written Integer observation can retain the native comparison
        // in the kernel. Match both sides in their exact Integer reading.
        let goal_readings =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(goal);
        let Some((goal_lo, goal_hi, goal_strict)) = std::iter::once(goal)
            .chain(&goal_readings)
            .find_map(integer_order)
        else {
            return Ok(None);
        };
        let readings =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(source);
        for reading in std::iter::once(source).chain(&readings) {
            let Some((lo, hi, strict)) = integer_order(reading) else {
                continue;
            };
            if strict == goal_strict && same_reading(&lo, &goal_lo) && same_reading(&hi, &goal_hi) {
                return attempt::candidate_outcome(
                    input.driver().apply_step(ProofStep::CloseByFact),
                );
            }
            if !strict
                && goal_strict
                && same_reading(&hi, &goal_hi)
                && let (Some(successor), Some(lower)) = (lo.as_constant(), goal_lo.as_constant())
                && &(lower + BigInt::one()) == successor
            {
                let observed = observed_native_surface_comparison(goal, written);
                let Some((lower, ComparisonOperator::LessThan, upper)) =
                    integer_surface_ordered_parts(&observed)
                else {
                    return Ok(None);
                };
                let lower = Operand {
                    term: goal_lo.clone(),
                    surface: lower,
                };
                let upper = Operand {
                    term: goal_hi.clone(),
                    surface: upper,
                };
                let successor = integer_composition::add(lower.clone(), literal(&BigInt::one()));
                let proof = (|| {
                    let (proof, bound) =
                        prove_generated_claim(input, less_equal(&successor, &upper), None)?;
                    let strict_bound = relation(&lower, Op::LessThan, &upper);
                    let law = integer_law("lt_of_add_one_le", vec![lower, upper], vec![bound]);
                    let (proof, _) = prove_generated_claim(&proof, strict_bound, Some(law))?;
                    proof.driver().apply_step(ProofStep::CloseByFact)
                })();
                return attempt::candidate_outcome(proof);
            }
            if !strict || goal_strict {
                continue;
            }
            let Some((lower, ComparisonOperator::LessEqual, upper)) =
                integer_surface_ordered_parts(written)
            else {
                return Ok(None);
            };
            let one = literal(&BigInt::one());
            let (law, left, right, adjustment) =
                if let IntegerNode::Binary(IntOp::Add, value, increment) = goal_lo.node()
                    && same_reading(&value, &lo)
                    && increment.as_constant().is_some_and(num_traits::One::is_one)
                    && same_reading(&hi, &goal_hi)
                    && let SyntaxTerm::Add(observed, _) = lower
                {
                    ("add_one_le_of_lt", *observed, upper, None)
                } else if let (Some(bound), Some(target)) =
                    (lo.as_constant(), goal_lo.as_constant())
                    && hi == goal_hi
                    && &(bound + BigInt::one()) == target
                {
                    let original = literal(bound);
                    let shifted = integer_composition::add(original.clone(), one);
                    let goal = Operand {
                        term: goal_lo.clone(),
                        surface: lower,
                    };
                    (
                        "add_one_le_of_lt",
                        original.surface,
                        upper,
                        Some(relation(&goal, Op::Equal, &shifted)),
                    )
                } else if let (Some(bound), Some(target)) =
                    (hi.as_constant(), goal_hi.as_constant())
                    && lo == goal_lo
                    && &(bound - BigInt::one()) == target
                {
                    let original = literal(bound);
                    let shifted = integer_composition::subtract(original.clone(), one);
                    let goal = Operand {
                        term: goal_hi.clone(),
                        surface: upper,
                    };
                    (
                        "le_sub_one_of_lt",
                        lower,
                        original.surface,
                        Some(relation(&goal, Op::Equal, &shifted)),
                    )
                } else {
                    continue;
                };
            let left = Operand {
                term: lo,
                surface: left,
            };
            let right = Operand {
                term: hi,
                surface: right,
            };
            let granted = relation(&left, Op::LessThan, &right);
            let proof = (|| {
                let (observed, granted) = prove_generated_claim(input, granted, None)?;
                // The instantiated law retains its arithmetic endpoint.
                // Rewrite the printed literal to that exact expression.
                let rewritten = if let Some(adjustment) = adjustment {
                    observed.driver().apply_cited_rewrite(&adjustment)?
                } else {
                    observed
                };
                let (law, sources) = integer_law(law, vec![left, right], vec![granted]);
                rewritten
                    .driver()
                    .apply_cited_planned_theorem(law, &sources)?
                    .driver()
                    .apply_step(ProofStep::CloseByFact)
            })();
            return attempt::candidate_outcome(proof);
        }
        Ok(None)
    }

    /// Retain a native read's available domain or its recorded initialization.
    /// Observation identities themselves need only their outer range guards.
    pub(in crate::surface::proof) fn prepare_integer_read_domain(
        proof: &Proof<'a>,
        domain: CitedPremise,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("prepare_integer_read_domain");
        let scope = proof
            .driver()
            .open_have_kernel(domain.kernel, domain.spelling)?;
        if let Some(closed) =
            attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))?
        {
            return Ok(Some(closed.join()?));
        }
        Ok(None)
    }

    /// Discover connected bounds within the solve budget and replay the same
    /// proof as the selected form. The fast identity rule checks exact ranges.
    pub(in crate::surface::proof) fn try_bounded_observation_identity_closure(
        input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_bounded_observation_identity_closure");
        let Some(goal) = input
            .goal()
            .filter(|goal| bounded_observation_shape(goal).is_some())
        else {
            return Ok(None);
        };
        if input
            .goal_spelling()
            .as_ref()
            .is_none_or(has_retained_read_source)
        {
            return Ok(None);
        }
        let Some(candidates) =
            crate::kernel::search::proposition_search::arithmetic_connected_premises(
                input.facts().assumptions(),
                goal,
            )
        else {
            return Ok(None);
        };
        if candidates.len() > 64 {
            return Ok(None);
        }
        let Some(pairs) = Self::resolve_solve_premises(input, &candidates, &[]) else {
            return Ok(None);
        };
        let premises = pairs
            .into_iter()
            .map(|(kernel, spelling)| CitedPremise { kernel, spelling })
            .collect::<Vec<_>>();
        Self::try_bounded_observation_identity_using(input, &premises)
    }

    /// Weaken the selected bounds to the observation's exact range, then
    /// let known check the explicit operation or conversion.
    pub(in crate::surface::proof) fn try_bounded_observation_identity_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_bounded_observation_identity_using");
        let goal_spelling = input.goal_spelling();
        let (Some(goal), Some(surface)) = (input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        let Some(SyntaxProposition::Comparison {
            mut left,
            operator: ComparisonOperator::Equal,
            mut right,
        }) = integer_composition::canonical_surface(surface)
        else {
            return Ok(None);
        };
        // The native equality can include the C promotion of a narrow
        // operand. State the observations at their pre-promotion formats
        // before using the equality at the common comparison format.
        let mut observed = None;
        let shape = bounded_observation_shape(goal).or_else(|| {
            let (common, CompareRelation::Equal, [a, b], true) =
                goal.machine_comparison_operands()?
            else {
                return None;
            };
            let original = |value: MachineOperandView<'_>| {
                let (format, value) = value.narrow_widening32_operand().unwrap_or((common, value));
                value.observe(format).map(SharedIntegerTerm::from)
            };
            left = to_integer(&left);
            right = to_integer(&right);
            let comparison = CitedPremise {
                kernel: CitedPremise::integer_relation(Op::Equal, original(a)?, original(b)?),
                spelling: eq(left.clone(), right.clone()),
            };
            let shape = bounded_observation_shape(&comparison.kernel)?;
            observed = Some(comparison);
            Some(shape)
        });
        let Some((format, exact_on_left, exact)) = shape else {
            return Ok(None);
        };
        for premise in premises {
            let kernel = premise.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(None);
            }
        }
        let (source, result) = if exact_on_left {
            (left, right)
        } else {
            (right, left)
        };
        let (min, max) = format.bounds();
        let source_range = exact
            .machine()
            .map(|value| crate::kernel::machine_integer::range::observation_range(&value));
        let mut proof = input.clone();
        for (upper, endpoint) in [(false, min), (true, max)] {
            let bound =
                |n: &BigInt| CitedPremise::integer_bound(&exact, source.clone(), n.clone(), upper);
            let target = bound(&endpoint);
            let intrinsic = source_range.as_ref().and_then(|(min, max)| {
                if upper && max <= &endpoint {
                    Some(max)
                } else if !upper && min >= &endpoint {
                    Some(min)
                } else {
                    None
                }
            });
            if intrinsic == Some(&endpoint) {
                (proof, _) = prove_generated_claim(&proof, target, None)?;
                continue;
            }
            let granted;
            let premises = if let Some(intrinsic) = intrinsic {
                let (next, fact) = prove_generated_claim(&proof, bound(intrinsic), None)?;
                proof = next;
                granted = [fact];
                &granted[..]
            } else {
                premises
            };
            let scope = proof
                .driver()
                .open_have_kernel(target.kernel, target.spelling)?;
            let Some(closed) = scope.driver().try_integer_composition_using(premises)? else {
                return Ok(None);
            };
            proof = closed.join()?;
        }
        if let Some(comparison) = observed {
            let (next, comparison) = prove_generated_claim(&proof, comparison, None)?;
            proof = next;
            // C promotes a signed narrow result to uint32 when comparing it
            // with its unsigned source. That promotion preserves the value
            // only once the equality above supplies the unsigned range.
            if format.is_signed()
                && format.bits() < 32
                && exact
                    .machine()
                    .is_some_and(|value| value.ty() == MachineIntegerType::UInt32)
                && let Some((MachineIntegerType::UInt32, _, [a, b], true)) =
                    goal.machine_comparison_operands()
            {
                let Some(native) = integer_composition::observed_argument(&result) else {
                    return Ok(None);
                };
                let identity = if exact_on_left {
                    let Some(reversed) = comparison.reversed_equality() else {
                        return Ok(None);
                    };
                    reversed
                } else {
                    comparison
                };
                let Some((Op::Equal, [observed, _], true)) =
                    identity.kernel.written_integer_comparison()
                else {
                    return Ok(None);
                };
                let (min, max) = MachineIntegerType::UInt32.bounds();
                for (upper, endpoint) in [(false, min), (true, max)] {
                    let source_bound = CitedPremise::integer_bound(
                        &exact,
                        source.clone(),
                        endpoint.clone(),
                        upper,
                    );
                    (proof, _) = prove_generated_claim(&proof, source_bound, None)?;
                    let bound =
                        CitedPremise::integer_bound(&observed, result.clone(), endpoint, upper);
                    proof = proof
                        .driver()
                        .open_have_kernel(bound.kernel, bound.spelling)?
                        .driver()
                        .apply_cited_rewrite(&identity)?
                        .driver()
                        .apply_step(ProofStep::CloseByFact)?
                        .join()?;
                }
                let promoted = if exact_on_left { b } else { a };
                let Some(value) = promoted.observe(MachineIntegerType::UInt32) else {
                    return Ok(None);
                };
                let same = CitedPremise {
                    kernel: CitedPremise::integer_relation(Op::Equal, value.into(), observed),
                    spelling: eq(to_integer(&native_uint32_split_operand(native)), result),
                };
                (proof, _) = prove_generated_claim(&proof, same, None)?;
            }
        }
        proof.driver().apply_step(ProofStep::CloseByFact).map(Some)
    }

    /// Use one endpoint per operand, then weaken the resulting endpoint.
    /// All nonliteral endpoints come from the checked selected premises.
    pub(in crate::surface::proof) fn try_int32_add_sub_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_int32_add_sub_using");
        use crate::kernel::IntegerTerm;
        use integer_composition::less_equal;
        let Some((operator, [left, right], true)) = &input
            .goal()
            .and_then(Proposition::written_integer_comparison)
        else {
            return Ok(None);
        };
        if *operator == Op::Equal {
            return if Self::known_bridge_using(input, premises)? {
                input.driver().apply_step(ProofStep::CloseByFact).map(Some)
            } else {
                Ok(None)
            };
        }
        let (left, right) = match operator {
            Op::LessEqual => (left, right),
            Op::GreaterEqual => (right, left),
            _ => return Ok(None),
        };
        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison {
            left: written_left,
            right: written_right,
            ..
        }) = goal_spelling
            .as_ref()
            .and_then(integer_composition::canonical_surface)
        else {
            return Ok(None);
        };
        let lower = left.as_constant().is_some();
        let (result, written_result, limit) = if lower {
            (right, written_right, left)
        } else {
            (left, written_left, right)
        };
        let Some(limit) = limit.as_constant().and_then(ToPrimitive::to_i64) else {
            return Ok(None);
        };
        let (subtract, operands, written_a, written_b) = match (result.node(), &written_result) {
            (IntegerNode::Binary(IntOp::Add, a, b), SyntaxTerm::Add(written_a, written_b)) => {
                (false, [a, b], written_a, written_b)
            }
            (
                IntegerNode::Binary(IntOp::Subtract, a, b),
                SyntaxTerm::Subtract(written_a, written_b),
            ) => (true, [a, b], written_a, written_b),
            _ => return Ok(None),
        };
        // Subtracting a larger right operand gives a smaller result.
        let directions = [lower, lower != subtract];
        let literal = |term: &SharedIntegerTerm| {
            term.as_constant()
                .and_then(ToPrimitive::to_i32)
                .or_else(|| {
                    let value = term.machine()?;
                    value
                        .operand_view()
                        .direct_literal()?
                        .constant_at(value.ty())?
                        .to_integer()
                        .to_i32()
                })
        };
        let mut endpoints = operands.each_ref().map(literal);
        for source in premises {
            let premise = source.kernel.clone();
            if !input.facts().listed_premise_available(&premise, &[], false) {
                return Ok(None);
            }
            let readings =
                crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
                    &premise,
                );
            for premise in std::iter::once(&premise).chain(&readings) {
                let Some((lo, hi, false)) = &integer_order(premise) else {
                    continue;
                };
                for ((operand, slot), lower) in operands.iter().zip(&mut endpoints).zip(directions)
                {
                    let (value, endpoint) = if lower { (hi, lo) } else { (lo, hi) };
                    let Some(endpoint) = literal(endpoint) else {
                        continue;
                    };
                    if same_reading(operand, value)
                        && slot.is_none_or(|old| {
                            if lower {
                                endpoint > old
                            } else {
                                endpoint < old
                            }
                        })
                    {
                        *slot = Some(endpoint);
                    }
                }
            }
        }
        let [Some(a), Some(b)] = endpoints else {
            return Ok(None);
        };
        let total = if subtract {
            i64::from(a) - i64::from(b)
        } else {
            i64::from(a) + i64::from(b)
        };
        if (lower && total < limit) || (!lower && total > limit) {
            return Ok(None);
        }
        let literal = |value: i64| Operand {
            term: IntegerTerm::constant(value.into()).into(),
            surface: super::super::surface_synthesis::integer_typed_expression(number(value)),
        };
        let endpoint_a = literal(i64::from(a));
        let endpoint_b = literal(i64::from(b));
        let [left, right] = operands;
        let x = Operand {
            term: left,
            surface: (**written_a).clone(),
        };
        let y = Operand {
            term: right,
            surface: (**written_b).clone(),
        };
        let (a, b, c, d) = if lower {
            (endpoint_a.clone(), x, endpoint_b.clone(), y)
        } else {
            (x, endpoint_a.clone(), y, endpoint_b.clone())
        };
        // Keep the two endpoint terms in the law's conclusion. The numeric
        // total above only decides whether weakening the bound is possible.
        let (law, right_bound, middle) = if subtract {
            (
                "subtract_le",
                less_equal(&d, &c),
                integer_composition::subtract(endpoint_a, endpoint_b),
            )
        } else {
            (
                "add_le",
                less_equal(&c, &d),
                integer_composition::add(endpoint_a, endpoint_b),
            )
        };
        let sources = vec![less_equal(&a, &b), right_bound];
        let result = Operand {
            term: result.clone(),
            surface: written_result,
        };
        let (first, last) = if lower {
            (literal(limit), result)
        } else {
            (result, literal(limit))
        };
        let before = less_equal(&first, &middle);
        let after = less_equal(&middle, &last);
        let (combined, weakened) = if lower {
            (after, before)
        } else {
            (before, after)
        };
        let application = TheoremApplication {
            name: format!("click::integer::{law}"),
            arguments: vec![a.surface, b.surface, c.surface, d.surface].into(),
        };
        let (proof, combined) =
            prove_generated_claim(input, combined, Some((application, sources)))?;
        let (proof, weakened) = prove_generated_claim(&proof, weakened, None)?;
        let ordered = if lower {
            [weakened, combined]
        } else {
            [combined, weakened]
        };
        let proof = proof.driver().apply_cited_planned_theorem(
            TheoremApplication {
                name: "click::integer::le_trans".into(),
                arguments: vec![first.surface, middle.surface, last.surface].into(),
            },
            &ordered,
        )?;
        if proof.focused_discharged() {
            Ok(Some(proof))
        } else {
            // The law publishes <= even when the written goal uses >=.
            proof.driver().apply_step(ProofStep::CloseByFact).map(Some)
        }
    }

    /// Close a selected interval obligation by computing or composing bounds.
    /// A cast comparison asks for the uncast order over the same premises.
    pub(in crate::surface::proof) fn try_interval_fact_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_interval_fact_using");
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let mut selected = Vec::with_capacity(premises.len());
        for source in premises {
            let kernel = source.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(None);
            }
            selected.push(kernel);
        }
        let facts = crate::kernel::proof::PureFactStore::from_selected_premises(&selected);
        if crate::surface::planning::solve::computes_with_known(goal)
            || facts.pure_known_available(goal)
            || Self::known_bridge_using(input, premises)?
        {
            return input.driver().apply_step(ProofStep::CloseByFact).map(Some);
        }
        if let Some(closed) = Self::try_bounded_observation_identity_using(input, premises)? {
            return Ok(Some(closed));
        }
        // Native unsigned comparisons use their own observation, rather than
        // relabelling their bits int32. Transport a written cast explicitly.
        if let Some((order, casts)) = uncast_uint32_order(input, goal) {
            let mut proof = input.clone();
            let mut identities = Vec::new();
            for identity in casts {
                let scope = proof
                    .driver()
                    .open_have_kernel(identity.kernel, identity.spelling)?;
                let Some(closed) = scope.driver().try_interval_fact_using(premises)? else {
                    return Ok(None);
                };
                let (next, checked) = closed.join_cited()?;
                proof = next;
                identities.push(checked);
            }
            // Establish the uncast order separately and rewrite the original
            // comparison using precisely the identities just proved.
            let scope = proof
                .driver()
                .open_have_kernel(order.kernel, order.spelling)?;
            let Some(closed) = scope.driver().try_deduce_from(premises) else {
                return Ok(None);
            };
            proof = closed.join()?;
            for identity in &identities {
                proof = proof.driver().apply_cited_rewrite(identity)?;
            }
            return proof.driver().apply_step(ProofStep::CloseByFact).map(Some);
        }
        if let Some(closed) = Self::try_machine_bridge_using(input, premises)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_division_bound_using(input, premises)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_multiply_order_using(input, premises)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_product_bound_using(input, premises)? {
            return Ok(Some(closed));
        }
        Self::try_integer_composition_using(input, premises)
    }

    /// Use the selected positivity and exact subtraction identity to close a
    /// signed countdown bound. Keep both observations at their written points.
    pub(in crate::surface::proof) fn try_signed_countdown_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_countdown_using");
        use crate::kernel::IntegerTerm;

        const MAX_PREMISES: usize = 16;
        if premises.len() < 2 || premises.len() > MAX_PREMISES {
            return Ok(None);
        }
        let Some((zero, current)) = input.goal().and_then(signed_nonstrict_parts) else {
            return Ok(None);
        };
        if zero.0.written_input_view().word32_constant() != Some(0) {
            return Ok(None);
        }
        let goal_spelling = input.goal_spelling();
        let Some((_, ComparisonOperator::LessEqual, written_current)) = goal_spelling
            .as_ref()
            .and_then(integer_surface_ordered_parts)
        else {
            return Ok(None);
        };
        let current = current.0.retain(MachineIntegerType::Int32);

        let mut selected = Vec::with_capacity(premises.len());
        for source in premises {
            let premise = source.kernel.clone();
            if !input.facts().listed_premise_available(&premise, &[], false) {
                return Ok(None);
            }
            selected.push((premise, source));
        }

        let Some((difference, previous, amount)) = selected.iter().find_map(|(premise, source)| {
            let (Op::Equal, [left, right], true) = &premise.written_integer_comparison()?
            else {
                return None;
            };
            let (written_left, ComparisonOperator::Equal, written_right) =
                integer_surface_ordered_parts(&source.spelling)?
            else {
                return None;
            };
            for (result, exact, written_exact) in
                [(left, right, &written_right), (right, left, &written_left)]
            {
                let Some(observation) = result.machine() else {
                    continue;
                };
                if observation != current
                    && !input.facts().pure_known_available(&Proposition::condition_is(
                        crate::kernel::IntegerComparisonOperator::Equal.written(
                            IntegerTerm::Machine(current.clone()).into(),
                            result.clone(),
                        ),
                        true,
                    ))
                {
                    continue;
                }
                let IntegerNode::Binary(IntOp::Subtract, base, unit) = exact.node() else {
                    continue;
                };
                let SyntaxTerm::Subtract(written_base, written_unit) = written_exact else {
                    continue;
                };
                if unit
                    .value_reading_or_self()
                    .as_constant()
                    .and_then(ToPrimitive::to_i32)
                    != Some(1)
                    || !selected.iter().any(|(premise, _)| {
                        let readings =
                            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(premise);
                        std::iter::once(premise).chain(&readings).any(|reading| {
                            integer_order(reading).is_some_and(|(lower, upper, strict)| {
                                strict
                                    && lower
                                        .value_reading_or_self()
                                        .as_constant()
                                        .is_some_and(Zero::is_zero)
                                    && same_reading(&upper, &base)
                            })
                        })
                    })
                {
                    continue;
                }
                return Some((
                    Operand { term: exact.clone(), surface: written_exact.clone() },
                    Operand { term: base, surface: (**written_base).clone() },
                    Operand { term: unit, surface: (**written_unit).clone() },
                ));
            }
            None
        }) else {
            return Ok(None);
        };

        let proof = (|| {
            let zero = literal(&BigInt::zero());
            let one = literal(&BigInt::one());
            let observed = Operand {
                term: IntegerTerm::Machine(current).into(),
                surface: to_integer(&written_current),
            };
            let positive = relation(&zero, Op::LessThan, &previous);
            let (proof, positive) = prove_generated_claim(input, positive, None)?;
            let step = less_equal(
                &integer_composition::add(zero.clone(), one.clone()),
                &previous,
            );
            let law = integer_law(
                "add_one_le_of_lt",
                vec![zero.clone(), previous.clone()],
                vec![positive],
            );
            let (proof, _) = prove_generated_claim(&proof, step, Some(law))?;
            let (proof, lower) = prove_generated_claim(&proof, less_equal(&one, &previous), None)?;
            let (proof, unit) = prove_generated_claim(&proof, less_equal(&amount, &one), None)?;
            let exact = less_equal(
                &integer_composition::subtract(one.clone(), one.clone()),
                &difference,
            );
            let law = integer_law(
                "subtract_le",
                vec![one.clone(), previous, one, amount],
                vec![lower, unit],
            );
            let (proof, _) = prove_generated_claim(&proof, exact, Some(law))?;
            let identity = relation(&observed, Op::Equal, &difference);
            let (proof, identity) = prove_generated_claim(&proof, identity, None)?;
            let bound = less_equal(&zero, &observed);
            let proof = proof
                .driver()
                .open_have_kernel(bound.kernel, bound.spelling)?
                .driver()
                .apply_cited_rewrite(&identity)?
                .driver()
                .apply_step(ProofStep::CloseByFact)?
                .join()?;
            proof.driver().apply_step(ProofStep::CloseByFact)
        })();
        attempt::candidate_outcome(proof)
    }

    /// Prove a stated fact without any route back to a signed certificate.
    pub(in crate::surface::proof) fn ordinary_integer_fact(
        proof: &Proof<'a>,
        target: &CitedPremise,
        premises: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("ordinary_integer_fact");
        let scope = proof
            .driver()
            .open_have_kernel(target.kernel.clone(), target.spelling.clone())?;
        Self::prove_open_integer_fact(proof, scope, &target.spelling, premises)
    }

    /// Continue on the original `have` when a specialized interval proof
    /// misses. The scope owns both the lowered claim and its obligations.
    fn prove_open_integer_fact(
        proof: &Proof<'a>,
        scope: ProofScope<'a>,
        target: &SyntaxProposition,
        premises: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("prove_open_integer_fact");
        let mut atomic = Vec::new();
        let mut pending = premises.iter().rev().cloned().collect::<Vec<_>>();
        while let Some(premise) = pending.pop() {
            if let (SyntaxProposition::And(a, b), Proposition::And(ka, kb)) =
                (&premise.spelling, &premise.kernel)
            {
                pending.push(CitedPremise {
                    kernel: kb.as_ref().clone(),
                    spelling: b.as_ref().clone(),
                });
                pending.push(CitedPremise {
                    kernel: ka.as_ref().clone(),
                    spelling: a.as_ref().clone(),
                });
            } else {
                atomic.push(premise);
            }
        }
        let premises = atomic.as_slice();
        let retained = has_retained_read_source(target)
            || premises
                .iter()
                .any(|premise| has_retained_read_source(&premise.spelling));
        let add_sub = retained && scope.body().goal().is_some_and(is_int32_add_sub_obligation);
        let driver = scope.driver();
        if add_sub
            && let Some(closed) =
                attempt::candidate_outcome(driver.try_int32_add_sub_using(premises))?.flatten()
        {
            return Ok(Some(closed.join()?));
        }
        if retained && let Some(closed) = driver.try_signed_countdown_using(premises)? {
            return Ok(Some(closed.join()?));
        }
        if retained
            && let Some(closed) = {
                // A cited copy of the goal, or a goal-local computation,
                // needs no retained-read compatibility rule.
                let body = scope.body();
                let goal = body.goal();
                let mut known =
                    goal.is_some_and(crate::surface::planning::solve::computes_with_known);
                let mut sources = Vec::with_capacity(premises.len());
                let all_available = premises.iter().all(|source| {
                    let premise = source.kernel.clone();
                    known |= goal == Some(&premise);
                    let available = body.facts().listed_premise_available(&premise, &[], false);
                    sources.push(premise);
                    available
                });
                if all_available && !known {
                    for source in &sources {
                        if let Some(closed) = driver.try_native_integer_bound(source)?
                            && closed.is_complete()
                        {
                            return Ok(Some(closed.join()?));
                        }
                    }
                }
                if all_available && known {
                    attempt::candidate_outcome(driver.apply_step(ProofStep::CloseByFact))?
                } else {
                    None
                }
            }
            && closed.is_complete()
        {
            return Ok(Some(closed.join()?));
        }
        if let Some(closed) = driver.try_interval_fact_using(premises)? {
            return Ok(Some(closed.join()?));
        }
        // A visible initialized read need not be a stored pure fact. Keep
        // the original scope unless establishing a read extends the proof.
        let Some(goal) = scope.body().goal() else {
            return Ok(None);
        };
        let mut prepared = None;
        for domain in integer_composition::read_domains(goal, target, premises)? {
            let current = prepared.as_ref().unwrap_or(proof);
            if current
                .facts()
                .listed_premise_available(&domain.kernel, &[], false)
            {
                continue;
            }
            let Some(next) = Self::prepare_integer_read_domain(current, domain)? else {
                return Ok(None);
            };
            prepared = Some(next);
        }
        let mut scope = if let Some(proof) = prepared {
            let updated = proof
                .driver()
                .open_have_kernel(goal.clone(), target.clone())?;
            if let Some(closed) = updated.driver().try_interval_fact_using(premises)? {
                return Ok(Some(closed.join()?));
            }
            updated
        } else {
            scope
        };
        // These are the exact observation identities the plan published.
        // Rewrite the outermost recent operation first, leaving child values
        // opaque so their selected interval endpoints still name them directly.
        for premise in premises.iter().rev() {
            if let SyntaxProposition::Comparison {
                left: SyntaxTerm::Call { name, .. },
                operator: ComparisonOperator::Equal,
                ..
            } = &premise.spelling
                && name == "to_integer"
            {
                // Raising can already have expanded this local. Only
                // retain a rewrite if its left side still occurs.
                let Some(rewritten) =
                    attempt::candidate_outcome(scope.driver().apply_cited_rewrite(premise))?
                else {
                    continue;
                };
                scope = rewritten;
                if let Some(closed) = scope.driver().try_interval_fact_using(premises)? {
                    return Ok(Some(closed.join()?));
                }
            }
        }
        Ok(None)
    }

    pub(in crate::surface::proof) fn apply_signed_interval_composition(
        proof: &Proof<'a>,
        certificate: &SignedArithmeticPlan,
        premises: &[(Proposition, SyntaxProposition)],
        surface_goal: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("apply_signed_interval_composition");
        let mut operands = ArithmeticOperands::new(proof);
        let Some(goal) = proof.goal() else {
            return Ok(None);
        };
        let Some(target) = signed_target(&mut operands, goal, surface_goal) else {
            return Ok(None);
        };
        let mut proof = proof.clone();
        let observation = |index: usize| -> Option<SharedIntegerTerm> {
            let root = interval_root(certificate.nodes.get(index)?)?;
            Some(
                crate::kernel::MachineOperandView::Shared(root)
                    .observe(MachineIntegerType::Int32)?
                    .into(),
            )
        };
        let mut values = Vec::<Value>::with_capacity(certificate.nodes.len());
        // Keep the original premise order for the final endpoint proof.
        // Plan references stay in the planner's numbering throughout.
        let selected = certificate
            .nodes
            .iter()
            .filter_map(|node| {
                if let SignedArithmeticNode::Premise { index, .. } = node {
                    Some(*index)
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>();
        let sources = selected
            .into_iter()
            .map(|i| CitedPremise::from_pair(&premises[i]))
            .collect::<Vec<_>>();
        let mut identities = Vec::new();
        // Each endpoint fact is established once per certificate; a later
        // interval with the same endpoint cites the earlier `have`.
        let mut established = std::collections::HashSet::<Proposition>::new();
        let unstated_sums = extraction_only_sums(certificate);
        let last_interval = certificate.nodes.iter().rposition(|node| {
            crate::instrumentation::record_deterministic_work(1);
            interval_root(node).is_some()
        });
        for (node_index, node) in certificate.nodes.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            let mut inputs = Vec::new();
            let refs = node_refs(node);
            use SignedArithmeticNode::*;
            match node {
                Premise { index, .. } | DefinedPremise { index, .. } => {
                    // A definedness guard can be a range. Cite exactly what was selected.
                    values.push(Value::Claim(CitedPremise::from_pair(&premises[*index])));
                    continue;
                }
                Add { left, right, .. } if unstated_sums[node_index] => {
                    values.push(Value::Inputs(
                        [*left, *right]
                            .into_iter()
                            .flat_map(|index| values[index].facts())
                            .cloned()
                            .collect(),
                    ));
                    continue;
                }
                _ => (),
            }
            let interval = match node {
                IntervalFromAffine {
                    term, lower, upper, ..
                }
                | IntervalFromAffineDirect {
                    term, lower, upper, ..
                }
                | IntervalAtom {
                    term, lower, upper, ..
                } => {
                    let Some(surface) = operands.signed(term) else {
                        return Ok(None);
                    };
                    Some((surface, *lower, *upper))
                }
                IntervalIntersect { left, result, .. } => {
                    Some((values[*left].term().unwrap(), result.lower, result.upper))
                }
                IntervalAdd {
                    left,
                    right,
                    result,
                    ..
                }
                | IntervalSubtract {
                    left,
                    right,
                    result,
                    ..
                }
                | IntervalMultiply {
                    left,
                    right,
                    result,
                    ..
                } => {
                    let (a, b) = (
                        Box::new(values[*left].term().unwrap()),
                        Box::new(values[*right].term().unwrap()),
                    );
                    let term = match node {
                        IntervalAdd { .. } => SyntaxTerm::Add(a, b),
                        IntervalSubtract { .. } => SyntaxTerm::Subtract(a, b),
                        _ => SyntaxTerm::Multiply(a, b),
                    };
                    Some((term, result.lower, result.upper))
                }
                IntervalAddBounded {
                    left,
                    right,
                    result,
                    ..
                } => Some((
                    SyntaxTerm::Add(
                        Box::new(values[*left].term().unwrap()),
                        Box::new(values[*right].term().unwrap()),
                    ),
                    result.lower,
                    result.upper,
                )),
                IntervalRemainder {
                    operand,
                    divisor,
                    result,
                    ..
                } => Some((
                    SyntaxTerm::Remainder(
                        Box::new(values[*operand].term().unwrap()),
                        Box::new(number(i64::from(*divisor))),
                    ),
                    result.lower,
                    result.upper,
                )),
                IntervalRemainderAdd {
                    operand,
                    addend,
                    divisor,
                    result,
                    ..
                } => Some((
                    SyntaxTerm::Remainder(
                        Box::new(SyntaxTerm::Add(
                            Box::new(values[*operand].term().unwrap()),
                            Box::new(number(i64::from(*addend))),
                        )),
                        Box::new(number(i64::from(*divisor))),
                    ),
                    result.lower,
                    result.upper,
                )),
                IntervalShiftLeft {
                    operand,
                    shift,
                    result,
                    ..
                } => Some((
                    SyntaxTerm::ShiftLeft(
                        Box::new(values[*operand].term().unwrap()),
                        Box::new(number(i64::from(*shift))),
                    ),
                    result.lower,
                    result.upper,
                )),
                IntervalArithmeticShiftRight {
                    operand,
                    shift,
                    result,
                    ..
                } => Some((
                    SyntaxTerm::ShiftRight(
                        Box::new(values[*operand].term().unwrap()),
                        Box::new(number(i64::from(*shift))),
                    ),
                    result.lower,
                    result.upper,
                )),
                IntervalBitwiseAnd {
                    operand,
                    mask,
                    result,
                    ..
                } => Some((
                    SyntaxTerm::BitwiseAnd(
                        Box::new(values[*operand].term().unwrap()),
                        Box::new(number(i64::from(*mask as i32))),
                    ),
                    result.lower,
                    result.upper,
                )),
                IntervalNarrowedCast {
                    operand,
                    destination,
                    result,
                    ..
                } => Some((
                    SyntaxTerm::CUnary {
                        operand: Box::new(values[*operand].term().unwrap()),
                        op: CUnaryOp::Cast(CastShape::new(
                            destination.program_type(),
                            crate::kernel::IntegerCastMode::Standard,
                        )),
                    },
                    result.lower,
                    result.upper,
                )),
                _ => None,
            };
            for index in refs {
                inputs.extend_from_slice(values[index].facts());
            }
            if interval.is_none() {
                let Some(claim) = affine_fact(
                    node,
                    &values,
                    &mut operands,
                    (node_index == certificate.conclusion).then_some(&target),
                ) else {
                    return Ok(None);
                };
                let scope = proof
                    .driver()
                    .open_have_kernel(claim.kernel.clone(), claim.spelling.clone())?;
                proof = if let Some(closed) = scope.driver().try_interval_fact_using(&inputs)? {
                    closed.join()?
                } else {
                    inputs.extend_from_slice(&identities);
                    let Some(next) =
                        Self::prove_open_integer_fact(&proof, scope, &claim.spelling, &inputs)?
                    else {
                        return Ok(None);
                    };
                    next
                };
                values.push(Value::Claim(claim));
            } else if let Some((term, lo, hi)) = interval {
                let Some(observed_value) = observation(node_index) else {
                    return Ok(None);
                };
                if let IntervalNarrowedCast { operand, .. } = node {
                    let Some(original) = observation(*operand) else {
                        return Ok(None);
                    };
                    let identity = eq(observed(&term), observed(&values[*operand].term().unwrap()));
                    let kernel =
                        CitedPremise::integer_relation(Op::Equal, observed_value.clone(), original);
                    let identity = CitedPremise {
                        kernel,
                        spelling: identity,
                    };
                    let Some(next) =
                        Self::ordinary_integer_fact(&proof, &identity, values[*operand].facts())?
                    else {
                        return Ok(None);
                    };
                    proof = next;
                    inputs.push(identity.clone());
                    identities.push(identity);
                }
                if let IntervalRemainderAdd {
                    operand,
                    remainder,
                    addend,
                    divisor,
                    ..
                } = node
                {
                    use integer_composition::{add, multiply, quotient, subtract};
                    let base = values[*operand].term().unwrap();
                    let old_remainder = values[*remainder].term().unwrap();
                    let Some(root) = interval_root(node) else {
                        return Ok(None);
                    };
                    let Some((
                        MachineIntegerType::Int32,
                        MachineBinaryOp::Remainder,
                        [dividend, _],
                    )) = MachineOperandView::Shared(root).binary()
                    else {
                        return Ok(None);
                    };
                    let (Some(x), Some(sum_value), Some(old)) = (
                        observation(*operand),
                        dividend.observe(MachineIntegerType::Int32),
                        observation(*remainder),
                    ) else {
                        return Ok(None);
                    };
                    let k = literal(&BigInt::from(*addend));
                    let d = literal(&BigInt::from(*divisor));
                    let zero = literal(&BigInt::zero());
                    let one = literal(&BigInt::one());
                    let x = Operand {
                        term: x,
                        surface: observed(&base),
                    };
                    let sum = SyntaxTerm::Add(Box::new(base.clone()), Box::new(k.surface.clone()));
                    let native_sum = Operand {
                        term: sum_value.into(),
                        surface: observed(&sum),
                    };
                    let old = Operand {
                        term: old,
                        surface: observed(&old_remainder),
                    };
                    let new = Operand {
                        term: observed_value.clone(),
                        surface: observed(&term),
                    };
                    let n = add(x.clone(), k.clone());
                    let mut checked_bounds = Vec::with_capacity(2);
                    for (upper, bound) in [(false, i32::MIN), (true, i32::MAX)] {
                        let bound = CitedPremise::integer_bound(
                            &n.term,
                            n.surface.clone(),
                            BigInt::from(bound),
                            upper,
                        );
                        let Some(next) =
                            Self::ordinary_integer_fact(&proof, &bound, values[*operand].facts())?
                        else {
                            return Ok(None);
                        };
                        proof = next;
                        checked_bounds.push(bound);
                    }
                    let sum_identity = relation(&native_sum, Op::Equal, &n);
                    let Some(next) =
                        Self::ordinary_integer_fact(&proof, &sum_identity, &checked_bounds)?
                    else {
                        return Ok(None);
                    };
                    let (next, positive) =
                        prove_generated_claim(&next, less_equal(&one, &d), None)?;
                    let (next, nonzero) =
                        prove_generated_claim(&next, relation(&d, Op::NotEqual, &zero), None)?;
                    proof = next;

                    let math_old = integer_composition::remainder(x.clone(), d.clone());
                    let math_new = integer_composition::remainder(native_sum.clone(), d.clone());
                    let mut observations = Vec::new();
                    // IntervalRemainderAdd has a positive int32 literal
                    // divisor. The native zero and MIN / -1 cases therefore
                    // close by computation for both remainders. Only the
                    // original read and the new sum can have a domain here.
                    let Some(root) = interval_root(&certificate.nodes[*operand]) else {
                        return Ok(None);
                    };
                    let read = CitedPremise::read_domain(
                        MachineOperandView::Shared(root),
                        MachineIntegerType::Int32,
                        &base,
                    );
                    let Some(addition) = CitedPremise::signed_sum_domain(dividend, &sum) else {
                        return Ok(None);
                    };
                    for (dividend, guard, result, mathematical) in [
                        (base, read, &old, &math_old),
                        (sum, Some(addition), &new, &math_new),
                    ] {
                        let mut guards = Vec::with_capacity(2);
                        if let Some(guard) = guard {
                            let (next, checked) = proof.driver().have_by_fact(guard)?;
                            proof = next;
                            guards.push(checked);
                        }
                        guards.push(nonzero.clone());
                        let identity = relation(result, Op::Equal, mathematical);
                        let law = TheoremApplication {
                            name: "click::integer::int32_remainder_to_integer".into(),
                            arguments: vec![dividend, d.surface.clone()].into(),
                        };
                        let (next, checked) =
                            prove_generated_claim(&proof, identity, Some((law, guards)))?;
                        proof = next;
                        observations.push(checked);
                    }
                    let Value::Interval {
                        lower_endpoint: old_lo,
                        ..
                    } = &values[*remainder]
                    else {
                        return Ok(None);
                    };
                    let shift = (*old_lo + i64::from(*addend)).div_euclid(i64::from(*divisor));
                    let adjustment = i64::from(*addend) - shift * i64::from(*divisor);
                    let shift = literal(&BigInt::from(shift));
                    let adjustment = literal(&BigInt::from(adjustment));
                    let q = quotient(x.clone(), d.clone());
                    let translated_q = add(q.clone(), shift.clone());
                    let residue = add(old, adjustment.clone());

                    let product = multiply(q.clone(), d.clone());
                    let reconstructed = add(product.clone(), math_old.clone());
                    let original = relation(&x, Op::Equal, &reconstructed);
                    let law = integer_law(
                        "truncation_identity",
                        vec![x.clone(), d.clone()],
                        vec![nonzero.clone()],
                    );
                    let (next, original) = prove_generated_claim(&proof, original, Some(law))?;
                    let shifted_product = multiply(translated_q.clone(), d.clone());
                    let distributed = add(product, multiply(shift.clone(), d.clone()));
                    let expanded = relation(&shifted_product, Op::Equal, &distributed);
                    let law = integer_law(
                        "multiply_add",
                        vec![q, shift, d.clone()],
                        vec![nonzero.clone()],
                    );
                    let (next, expanded) = prove_generated_claim(&next, expanded, Some(law))?;
                    let rhs = add(reconstructed.clone(), k.clone());
                    let law = integer_law(
                        "equal_add",
                        vec![x, reconstructed, k.clone(), k],
                        vec![original, nonzero.clone()],
                    );
                    let (next, _) =
                        prove_generated_claim(&next, relation(&n, Op::Equal, &rhs), Some(law))?;
                    let collected = add(distributed, add(math_old, adjustment));
                    let (next, algebra) =
                        prove_generated_claim(&next, relation(&collected, Op::Equal, &rhs), None)?;
                    let reconstruction =
                        relation(&n, Op::Equal, &add(shifted_product, residue.clone()));
                    let (next, reconstruction) = prove_rewritten_claim(
                        &next,
                        reconstruction,
                        &[&expanded, &observations[0], &algebra],
                    )?;
                    proof = next;
                    let mut guards = vec![nonzero, positive];
                    for guard in [
                        less_equal(&zero, &n),
                        less_equal(&zero, &residue),
                        less_equal(&residue, &subtract(d.clone(), one)),
                    ] {
                        let Some(next) = Self::ordinary_integer_fact(&proof, &guard, &inputs)?
                        else {
                            return Ok(None);
                        };
                        proof = next;
                        guards.push(guard);
                    }
                    guards.push(reconstruction);
                    let mathematical = relation(
                        &integer_composition::remainder(n.clone(), d.clone()),
                        Op::Equal,
                        &residue,
                    );
                    let law = integer_law(
                        "nonnegative_remainder_from_reconstruction",
                        vec![n, d, translated_q, residue.clone()],
                        guards,
                    );
                    let (next, _) = prove_generated_claim(&proof, mathematical, Some(law))?;
                    let (next, translated) = prove_rewritten_claim(
                        &next,
                        relation(&new, Op::Equal, &residue),
                        &[&observations[1], &sum_identity],
                    )?;
                    proof = next;
                    inputs.push(translated.clone());
                    identities.push(translated);
                }
                // Prove the exact Integer range from the children's bounds,
                // then publish the native observation identity. Endpoint proofs
                // rewrite that identity and use ordinary Integer laws.
                let exact = match node {
                    IntervalAdd { left, right, .. }
                    | IntervalAddBounded { left, right, .. }
                    | IntervalSubtract { left, right, .. }
                    | IntervalMultiply { left, right, .. } => {
                        let operand = |index| {
                            Some(Operand {
                                term: observation(index)?,
                                surface: observed(&values[index].term()?),
                            })
                        };
                        let (Some(a), Some(b)) = (operand(*left), operand(*right)) else {
                            return Ok(None);
                        };
                        Some(match node {
                            IntervalSubtract { .. } => integer_composition::subtract(a, b),
                            IntervalMultiply { .. } => integer_composition::multiply(a, b),
                            _ => integer_composition::add(a, b),
                        })
                    }
                    _ => None,
                };
                let retained = |p: &CitedPremise| has_retained_read_source(&p.spelling);
                let retained_product =
                    matches!(node, IntervalMultiply { .. }) && inputs.iter().any(retained);
                let result_identity = if let Some(exact) = exact {
                    let mut checked_bounds = Vec::with_capacity(2);
                    for (upper, limit) in [(false, i32::MIN), (true, i32::MAX)] {
                        let bound = CitedPremise::integer_bound(
                            &exact.term,
                            exact.surface.clone(),
                            BigInt::from(limit),
                            upper,
                        );
                        let scope = proof
                            .driver()
                            .open_have_kernel(bound.kernel.clone(), bound.spelling.clone())?;
                        let product = if retained_product {
                            let candidate = (|| {
                                scope
                                    .driver()
                                    .try_product_bound_using(&inputs)?
                                    .filter(|closed| closed.is_complete())
                                    .map(|closed| closed.join())
                                    .transpose()
                            })();
                            attempt::candidate_outcome(candidate)?.flatten()
                        } else {
                            None
                        };
                        if let Some(next) = product {
                            proof = next;
                        } else if let Some(next) =
                            Self::prove_open_integer_fact(&proof, scope, &bound.spelling, &inputs)?
                        {
                            proof = next;
                        } else {
                            return Ok(None);
                        }
                        checked_bounds.push(bound);
                    }
                    let identity = CitedPremise {
                        kernel: CitedPremise::integer_relation(
                            Op::Equal,
                            observed_value.clone(),
                            exact.term,
                        ),
                        spelling: eq(observed(&term), exact.surface),
                    };
                    let Some(next) =
                        Self::ordinary_integer_fact(&proof, &identity, &checked_bounds)?
                    else {
                        return Ok(None);
                    };
                    proof = next;
                    inputs.push(identity.clone());
                    identities.push(identity.clone());
                    Some(identity)
                } else {
                    None
                };
                // The final operation can close the original goal directly
                // from its children's bounds. Avoid publishing an unused
                // pair of native endpoints and then restating that same goal.
                if last_interval == Some(node_index) {
                    let count = inputs.len();
                    inputs.extend_from_slice(&sources);
                    if let Some(closed) = Self::try_interval_fact_using(&proof, &inputs)? {
                        return Ok(Some(closed));
                    }
                    inputs.truncate(count);
                }
                let lower = le(number(lo), observed(&term));
                let upper = le(observed(&term), number(hi));
                let retained_identity = result_identity.filter(|_| {
                    retained_product
                        || (matches!(term, SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..))
                            && inputs.iter().any(retained))
                });
                let mut endpoint = |bound: SyntaxProposition,
                                    upper: bool|
                 -> Result<Option<CitedPremise>, ClickError> {
                    let kernel = CitedPremise::bound_kernel(
                        &observed_value,
                        BigInt::from(if upper { hi } else { lo }),
                        upper,
                    );
                    if established.contains(&kernel) {
                        return Ok(Some(CitedPremise {
                            kernel,
                            spelling: bound,
                        }));
                    }
                    let scope = proof
                        .driver()
                        .open_have_kernel(kernel.clone(), bound.clone())?;
                    let retained = if let Some(identity) = &retained_identity {
                        // Retain the native endpoint after proving its bound
                        // through the checked exact-operation identity.
                        let candidate = (|| {
                            let rewritten = scope.driver().apply_cited_rewrite(identity)?;
                            let closed = if retained_product {
                                rewritten.driver().try_product_bound_using(&inputs)?
                            } else {
                                rewritten.driver().try_int32_add_sub_using(&inputs)?
                            };
                            closed
                                .filter(|closed| closed.is_complete())
                                .map(|closed| closed.join())
                                .transpose()
                        })();
                        attempt::candidate_outcome(candidate)?.flatten()
                    } else {
                        None
                    };
                    if let Some(next) = retained {
                        proof = next;
                    } else if let Some(next) =
                        Self::prove_open_integer_fact(&proof, scope, &bound, &inputs)?
                    {
                        proof = next;
                    } else {
                        return Ok(None);
                    }
                    established.insert(kernel.clone());
                    Ok(Some(CitedPremise {
                        kernel,
                        spelling: bound,
                    }))
                };
                let Some(lower) = endpoint(lower, false)? else {
                    return Ok(None);
                };
                let Some(upper) = endpoint(upper, true)? else {
                    return Ok(None);
                };
                values.push(Value::Interval {
                    term,
                    bounds: [lower, upper],
                    lower_endpoint: lo,
                });
            }
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
        }
        let goal_spelling = proof.goal_spelling();
        if goal_spelling.as_ref().is_some_and(|goal| {
            !matches!(
                surface_comparison_with_anchored_operands(goal),
                SyntaxProposition::Comparison { .. }
            )
        }) && let Ok(closed) = proof.driver().apply_step(ProofStep::CloseByFact)
        {
            return Ok(Some(closed));
        }
        let (Some(goal), Some(target)) = (proof.goal(), goal_spelling.as_ref()) else {
            return Ok(Some(proof.driver().apply_step(ProofStep::CloseByFact)?));
        };
        let mut premises = values[certificate.conclusion].facts().to_vec();
        premises.extend(identities);
        let scope = Self::ordinary_integer_fact(
            &proof,
            &CitedPremise {
                kernel: goal.clone(),
                spelling: target.clone(),
            },
            &premises,
        )?;
        let Some(scope) = scope else {
            return Ok(None);
        };
        Ok(Some(scope.driver().apply_step(ProofStep::CloseByFact)?))
    }
}

#[cfg(test)]
mod tests {
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };
    #[test]
    fn printed_sum_orders_a_greater_than_premise_like_its_less_than_spelling() {
        use super::{
            affine_sum, integer_composition::Comparison, native_observation_tests::with_goal,
        };
        use crate::kernel::proof::signed_arithmetic::{add_claim, signed_arithmetic_claim};
        use crate::surface::proof::surface_lowering::count_lowerings;

        with_goal(
            "theorem sum(a: int32, b: int32) {
                requires a > 0;
                requires b >= 0;
                requires 0 < a;
                ensures 0 + 0 < to_integer(a) + to_integer(b);
            }",
            |root, facts| {
                // Use the planner's exact sum. A separate addition in the
                // source can denote an Integer expression or a machine
                // operation and is not one of the selected native bounds.
                let claim = add_claim(
                    &signed_arithmetic_claim(&facts[0].kernel).unwrap(),
                    &signed_arithmetic_claim(&facts[1].kernel).unwrap(),
                )
                .unwrap();
                let sum = |i: usize| {
                    let strict = Comparison::of_fact(&facts[i]).unwrap();
                    let loose = Comparison::of_fact(&facts[1]).unwrap();
                    affine_sum(strict, loose, &claim).unwrap()
                };
                let ((direct, restated), count) = count_lowerings(|| (sum(0), sum(2)));
                assert_eq!(count, 0);
                assert_eq!(direct.kernel, restated.kernel);
                assert_eq!(direct.spelling, restated.spelling);
                // Pair the lower sides, even when only one premise uses `>`.
                assert_eq!(&direct.kernel, root.goal().unwrap());
                let replay = root
                    .lower_surface_proposition(&direct.spelling, "sum")
                    .unwrap();
                assert_eq!(replay, direct.kernel);
            },
        );
    }

    fn check(parameters: &str, requires: &str, goal: &str) {
        let source = format!(
            "theorem migrated({parameters}) {{ {requires} ensures {goal} by {{ deduce({}); }} }}",
            requires
                .replace("requires ", "")
                .trim_end_matches(';')
                .replace(';', ",")
        );
        let expanded = expand_c_claim_source_by_label(
            &source,
            &[],
            &crate::surface::claim_labels::claim(&source, &[], "ensures"),
        )
        .unwrap_or_else(|e| panic!("{}", e.message()));
        assert!(!expanded.contains("solve("), "{expanded}");
        assert!(!expanded.contains("normalize("), "{source}\n{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: expand and replay an equality from a sharpened bound"]
    fn equality_from_a_sharpened_signed_bound_replays() {
        check(
            "color: int32",
            "requires 0 <= color; requires color <= 1; requires not(color == 0);",
            "color == 1",
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.6s in the parallel gate"]
    fn signed_interval_addition_expands_ordinary() {
        check(
            "x: int32, y: int32",
            "requires x < y;",
            "to_integer(x + 1) <= to_integer(y)",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.8s in the parallel gate"]
    fn signed_interval_product_expands_ordinary() {
        check(
            "x: int32",
            "requires 0 <= x; requires x <= 10; requires defined(x * x);",
            "to_integer((x * x) as int32) <= 100",
        );
    }
    #[test]
    fn signed_read_bounds_replay_with_weakening() {
        // The signed endpoint rule handles int32 limits on retained reads.
        // Ordinary bounds on scalar variables take the general arithmetic path.
        let c = [(
            "signed.c",
            "struct pair { int x; int y; }; void bounded(struct pair *p) {}",
        )];
        for (first, goal, law) in [
            (
                "to_integer(p->x) <= 5",
                "to_integer(p->x) + to_integer(p->y) <= 2147483647",
                "integer::add_le(",
            ),
            (
                "5 <= to_integer(p->x)",
                "-2147483648 <= to_integer(p->x) - to_integer(p->y)",
                "integer::subtract_le(",
            ),
        ] {
            let source = format!(
                r#"verifying "signed.c";
                void bounded(struct pair *p) {{
                    owns p->x;
                    owns p->y;
                    requires {first};
                    requires to_integer(p->y) <= 2;
                }} by {{
                    have {goal} by {{ deduce({first}, to_integer(p->y) <= 2); }}
                    step();
                }}"#
            );
            let expanded = crate::surface::claim_labels::expand_claim(&source, &c, "} ‸by {");
            assert!(expanded.contains(law), "{expanded}");
            assert!(expanded.contains("integer::le_trans("), "{expanded}");
            without_implicit_solve(|| verify_c_sources(&expanded, &c))
                .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
        }
    }

    #[test]
    fn signed_interval_mask_expands_ordinary() {
        check("x: int32", "", "(x & 255) <= 255");
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.2s in the parallel gate"]
    fn native_interval_observations_survive_fresh_replay() {
        check(
            "x: int32",
            "requires 0 <= x; requires x <= 100; requires defined(x << 2);",
            "to_integer((x << 2) as int32) <= 400",
        );
        check(
            "x: int32",
            "requires -100 <= x; requires x <= -1;",
            "to_integer((x >> 2) as int32) <= -1",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: complete signed interval expansion and fresh replay"]
    fn signed_interval_operations_expand_and_replay_without_certificates() {
        let mut failures = Vec::new();
        for (requirements, goal) in [
            (
                "requires 0 <= x; requires x <= 100;",
                "to_integer(x + 1) <= to_integer(x + 2)",
            ),
            ("requires 0 <= x;", "to_integer(x - 1) < to_integer(x)"),
            (
                "requires 0 <= x; requires x <= 10;",
                "to_integer((x + x) as int32) <= 20",
            ),
            (
                "requires 0 <= x; requires x <= 100; requires defined(x % 7);",
                "to_integer((x % 7) as int32) <= 6",
            ),
            (
                "requires 0 <= x; requires x <= 100; requires 0 <= x % 8; requires x % 8 <= 2;",
                "to_integer(((x + 1) % 8) as int32) <= 3",
            ),
            (
                "requires 0 <= x; requires x <= 100; requires 6 <= x % 8; requires x % 8 <= 7;",
                "to_integer(((x + 3) % 8) as int32) <= 2",
            ),
            (
                "requires 8 <= x; requires x <= 100; requires 2 <= x % 8; requires x % 8 <= 3;",
                "1 <= to_integer(((x + -1) % 8) as int32)",
            ),
            (
                "requires -10 <= x; requires x <= 10;",
                "to_integer(x as int8) == to_integer(x)",
            ),
            (
                "requires 0 <= x; requires x <= 100;",
                "(x as uint32) <= 100u32",
            ),
        ] {
            if std::panic::catch_unwind(|| check("x: int32", requirements, goal)).is_err() {
                failures.push(goal);
            }
        }
        for (parameters, requirements, goal) in [
            (
                "a: int32, b: int32",
                "requires a == b + 1; requires 0 <= b; requires b <= 100;",
                "to_integer(a - 1) == to_integer(b)",
            ),
            (
                "a: int64",
                "requires a > -9223372036854775808i64;",
                "defined(-a)",
            ),
        ] {
            if std::panic::catch_unwind(|| check(parameters, requirements, goal)).is_err() {
                failures.push(goal);
            }
        }
        assert!(failures.is_empty(), "{failures:?}");
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.0s in the parallel gate"]
    fn signed_interval_migration_rejects_missing_evidence_and_undefined_operations() {
        for source in [
            "theorem rejected(x: int32,y: int32) {requires 0<=x; requires x<=10; requires 0<=y; requires y<=10; ensures defined(x+y) by {deduce(0<=x,0<=y);}}",
            "theorem rejected(x: int32,y: int32) {requires defined(x+y); ensures defined(x+y) by {deduce();}}",
            "theorem rejected(a: int32,b: int32) {requires 0<=a; requires 0<=b; requires defined(a+b); ensures 0<=to_integer(a+b) by {deduce(0<=a,0<=b);}}",
            "theorem rejected(x: int32) {requires x==1; ensures defined(x+1) by {deduce(x==1,defined(x+2147483647));}}",
            "theorem rejected(x: int32,y: int32) {requires x<=y; ensures to_integer(x+1)<=to_integer(y) by {deduce(x<=y);}}",
            "theorem rejected(x: int64) {requires x==9223372036854775807i64; ensures defined(x+1i64) by {deduce(x==9223372036854775807i64);}}",
            "theorem rejected(x: int32) {requires x == -1; ensures defined(x << 1) by {deduce(x == -1);}}",
            "theorem rejected(x: int32) {requires x == -2147483648; ensures defined(x % -1) by {deduce(x == -2147483648);}}",
        ] {
            crate::surface::parse(source).unwrap();
            assert!(
                verify_c_sources(source, &[]).is_err(),
                "accepted missing evidence: {source}"
            );
        }
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: C field-read definedness expansion and replay"]
    fn signed_definedness_over_a_produced_read_expands_ordinary() {
        let c = "struct pool { int32 used; int32 capacity; }; void init(struct pool* pool, int32 capacity) { pool->capacity = capacity; } void f(struct pool* pool) { init(pool, 1); }";
        let source = r#"
resource control(pool: struct pool*) { owns *pool; }
verifying "read.c";
void init(struct pool* pool,int32 capacity) {
    consumes *pool;
    produces control(pool);
    ensures pool->capacity == capacity;
    ensures defined(pool->capacity);
} by {step(); fold(control(pool));}
void f(struct pool* pool) {consumes *pool; produces control(pool);}
by {step(); have defined(pool->capacity - 1) by close();}
"#;
        let mut expanded = source.to_owned();
        for function in ["init", "f"] {
            expanded = crate::surface::expand_c_claim_source(
                &expanded,
                &[("read.c", c)],
                function,
                crate::surface::ContractProofClaim::Grouped,
            )
            .unwrap();
        }
        without_implicit_solve(|| verify_c_sources(&expanded, &[("read.c", c)]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn signed_definedness_32_expands_ordinary() {
        check(
            "x: int32, y: int32",
            "requires 0 <= x; requires x <= 10; requires 0 <= y; requires y <= 20;",
            "defined(x + y)",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.0s in the parallel gate"]
    fn signed_definedness_64_expands_ordinary() {
        check(
            "x: int64, y: int64",
            "requires 0i64 <= x; requires x <= 10i64; requires 0i64 <= y; requires y <= 20i64;",
            "defined(x - y)",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: grouped struct-field expansion and strict replay"]
    fn signed_unfolded_struct_field_expands_and_replays_with_scalar_reads() {
        let c = "struct pair { int32 low; int32 high; }; void bump(struct pair* pair) { pair->low = pair->low + 1; }";
        let source = r#"
            predicate ordered_pair(pair: struct pair*) { 0 <= pair->low and pair->low <= pair->high }
            verifying "bump.c";
            void bump(struct pair* pair) {
                requires ordered_pair(pair);
                requires pair->low < pair->high;
                owns *pair;
                ensures ordered_pair(pair);
            } by { reveal(ordered_pair(pair)); step_until(function.exit); close(); }
        "#;
        let expanded = crate::surface::expand_c_claim_source(
            source,
            &[("bump.c", c)],
            "bump",
            crate::surface::ContractProofClaim::Grouped,
        )
        .unwrap_or_else(|error| panic!("{}", error.message()));
        without_implicit_solve(|| verify_c_sources(&expanded, &[("bump.c", c)]))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
    }
}

#[cfg(test)]
mod bounded_cast_tests {
    #[cfg(not(feature = "fast-gate"))]
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: bounded cast expansion and strict replay matrix"]
    fn bounded_cast_identities_expand_as_explicit_range_proofs() {
        for (ty, lower, upper, identity) in [
            (
                "int32",
                "1 <= to_integer(x)",
                "to_integer(x) <= 100",
                "to_integer(x as uint32) == to_integer(x)",
            ),
            (
                "uint64",
                "1u64 <= x",
                "x <= 100u64",
                "to_integer(x) == to_integer(x as uint32)",
            ),
            (
                "int64",
                "-100 <= to_integer(x)",
                "to_integer(x) <= 100",
                "to_integer(x as int8) == to_integer(x)",
            ),
            (
                "uint32",
                "0 <= to_integer(x)",
                "to_integer(x) <= 4294967295",
                "to_integer(x as uint64) == to_integer(x)",
            ),
        ] {
            for tactic in [format!("deduce({lower}, {upper});"), "close();".into()] {
                let source = format!(
                    "theorem cast_identity(x: {ty}) {{ requires {lower}; requires {upper}; ensures {identity} by {{ {tactic} }} }}"
                );
                let expanded = expand_c_claim_source_by_label(
                    &source,
                    &[],
                    &crate::surface::claim_labels::claim(&source, &[], "ensures"),
                )
                .unwrap_or_else(|error| panic!("{}\n{source}", error.message()));
                assert!(expanded.contains("close()"), "{expanded}");
                assert!(!expanded.contains("normalize("), "{expanded}");
                assert!(!expanded.contains("solve("), "{expanded}");
                without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                    .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
            }
        }

        for source in [
            "theorem omitted(x: int64) { requires 1 <= to_integer(x); requires to_integer(x) <= 100; ensures to_integer(x as uint32) == to_integer(x) by { deduce(to_integer(x) <= 100); } }",
            "theorem wraps(x: uint64) { requires 0u64 <= x; requires x <= 4294967296u64; ensures to_integer(x as uint32) == to_integer(x) by { deduce(0u64 <= x, x <= 4294967296u64); } }",
        ] {
            crate::surface::parse(source).expect("bounded cast refusal should parse");
            assert!(verify_c_sources(source, &[]).is_err(), "{source}");
        }
    }
}
