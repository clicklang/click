//! Bounded planning for pointer, finite-float, and native arithmetic facts.
//! Plans expand into ordinary library applications and normalization.

use super::*;
use crate::kernel::proof::arithmetic_special::{
    SpecialArithmeticNode as KernelNode, SpecialArithmeticPlan as KernelPlan, float_bound_weakens,
    is_float_bound, signed_constant_bound_on_view, signed_definedness_query,
};
use crate::kernel::{CompareRelation, MachineIntegerType};
use crate::kernel::{FloatClassification, Proposition};
use crate::kernel::{FloatOperandView as Float, MachineBinaryOp, MachineOperandView as Word};
use crate::kernel::{
    KernelAddressOffset as Offset, PointerEquality, SharedAddress, SharedAddressOffset,
};
use crate::kernel::{constant_i64, constant_u32, constant_u64};
use crate::surface::{SpecialArithmeticNode, SpecializedCompositionPlan};

pub(super) fn plan_special_arithmetic(
    goal: &Proposition,
    premises: &[Proposition],
) -> Option<KernelPlan> {
    if !charge_proposition(goal) {
        return None;
    }
    if let Proposition::ConditionIs(condition, value) = goal
        && crate::kernel::PureFactContext::new()
            .widened_unsigned_sum_bound_premises(condition.producer_view())
            .is_some()
    {
        let context = premises
            .iter()
            .fold(crate::kernel::PureFactContext::new(), |context, premise| {
                context.assume_proposition(premise.clone())
            });
        if context.decide_widened_sum_bound(condition.producer_view()) == Some(*value) {
            return Some(KernelPlan {
                nodes: vec![KernelNode::UnsignedSumBound {
                    bounds: (0..premises.len()).collect(),
                    result: goal.clone(),
                }],
                conclusion: 0,
            });
        }
    }
    // `defined(a + b)` or `defined(a - b)` over `int32` or `int64`: cite
    // exactly the listed premises that bound an operand by a constant of
    // the goal's width. The kernel recomputes the operand ranges and
    // refuses a result that can leave that width.
    if let Some((width, operands, _)) = signed_definedness_query(goal) {
        let bounds = premises
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (charge_proposition(p)
                    && (signed_constant_bound_on_view(width, p, operands[0].operand_view())
                        .is_some()
                        || signed_constant_bound_on_view(width, p, operands[1].operand_view())
                            .is_some()))
                .then_some(i)
            })
            .collect();
        return Some(KernelPlan {
            nodes: vec![KernelNode::SignedDefined {
                width,
                bounds,
                result: goal.clone(),
            }],
            conclusion: 0,
        });
    }
    if is_float_bound(goal)
        && let Some(premise) = premises
            .iter()
            .position(|premise| charge_proposition(premise) && float_bound_weakens(premise, goal))
    {
        return Some(KernelPlan {
            nodes: vec![KernelNode::FloatBound {
                premise,
                result: goal.clone(),
            }],
            conclusion: 0,
        });
    }
    if let Some(finite) = float_finite_premise(goal, premises) {
        return Some(KernelPlan {
            nodes: vec![KernelNode::FloatReflexive {
                finite,
                result: goal.clone(),
            }],
            conclusion: 0,
        });
    }
    if is_alignment_goal(goal) {
        return Some(KernelPlan {
            nodes: vec![KernelNode::PointerAlignment {
                premise: premises
                    .iter()
                    .position(|p| charge_proposition(p) && is_positive_alignment(p)),
                result: goal.clone(),
            }],
            conclusion: 0,
        });
    }
    if is_pointer_relation(goal)
        && let Some(relation) = premises
            .iter()
            .position(|p| charge_proposition(p) && is_pointer_relation(p))
    {
        let bounds = premises
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (i != relation && charge_proposition(p) && is_pointer_translation_bound(p))
                    .then_some(i)
            })
            .collect();
        return Some(KernelPlan {
            nodes: vec![KernelNode::PointerTranslation {
                relation,
                bounds,
                result: goal.clone(),
            }],
            conclusion: 0,
        });
    }
    if is_bitvector64_equality(goal)
        && let Some(relation) = premises
            .iter()
            .position(|p| charge_proposition(p) && is_word_equality(p))
    {
        let alignments: Vec<usize> = premises
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (i != relation
                    && charge_proposition(p)
                    && is_positive_alignment(p)
                    && alignment_is_relevant(p, &premises[relation], goal))
                .then_some(i)
            })
            .collect();
        if !alignments.is_empty() {
            return Some(KernelPlan {
                nodes: vec![KernelNode::PointerWordEquality {
                    relation,
                    alignments,
                    result: goal.clone(),
                }],
                conclusion: 0,
            });
        }
    }
    if let Some(bounds) = cast_identity_bounds(goal, premises) {
        return Some(KernelPlan {
            nodes: vec![KernelNode::IntegerCastIdentity {
                bounds,
                result: goal.clone(),
            }],
            conclusion: 0,
        });
    }
    if is_bitvector64_goal(goal) {
        let alignments = premises
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (charge_proposition(p)
                    && is_positive_alignment(p)
                    && alignment_is_relevant(p, goal, goal))
                .then_some(i)
            })
            .collect::<Vec<_>>();
        if !alignments.is_empty() {
            return Some(KernelPlan {
                nodes: vec![KernelNode::PointerWordFromAlignment {
                    alignments,
                    result: goal.clone(),
                }],
                conclusion: 0,
            });
        }
    }
    None
}

pub(in crate::surface) fn special_plan_to_surface(
    plan: &KernelPlan,
    premises: &[SyntaxProposition],
    goal: &SyntaxProposition,
) -> SpecializedCompositionPlan {
    let nodes = plan
        .nodes
        .iter()
        .map(|node| match node {
            KernelNode::PointerTranslation {
                relation, bounds, ..
            } => SpecialArithmeticNode::PointerTranslation {
                relation: *relation,
                bounds: bounds.clone(),
                result: goal.clone(),
            },
            KernelNode::PointerAlignment { premise, .. } => {
                SpecialArithmeticNode::PointerAlignment {
                    premise: *premise,
                    result: goal.clone(),
                }
            }
            KernelNode::PointerWordEquality {
                relation,
                alignments,
                ..
            } => SpecialArithmeticNode::PointerWordEquality {
                relation: *relation,
                alignments: alignments.clone(),
                result: goal.clone(),
            },
            KernelNode::PointerWordFromAlignment { alignments, .. } => {
                SpecialArithmeticNode::PointerWordFromAlignment {
                    alignments: alignments.clone(),
                    result: goal.clone(),
                }
            }
            KernelNode::FloatBound { premise, .. } => SpecialArithmeticNode::FloatBound {
                premise: *premise,
                result: goal.clone(),
            },
            KernelNode::FloatReflexive { finite, .. } => SpecialArithmeticNode::FloatReflexive {
                finite: *finite,
                result: goal.clone(),
            },
            KernelNode::UnsignedSumBound { bounds, .. } => {
                SpecialArithmeticNode::UnsignedSumBound {
                    bounds: bounds.clone(),
                    result: goal.clone(),
                }
            }
            KernelNode::IntegerCastIdentity { bounds, .. } => {
                SpecialArithmeticNode::IntegerCastIdentity {
                    bounds: bounds.clone(),
                    result: goal.clone(),
                }
            }

            KernelNode::SignedDefined { width, bounds, .. } => {
                SpecialArithmeticNode::SignedDefined {
                    width: *width,
                    bounds: bounds.clone(),
                    result: goal.clone(),
                }
            }
        })
        .collect();
    let (premises, nodes) = cited_premises_only(premises, nodes);
    SpecializedCompositionPlan {
        premises,
        nodes,
        conclusion: plan.conclusion,
    }
}

/// The premise indices a node cites, for renumbering.
fn cited_premise_indices(node: &mut SpecialArithmeticNode) -> Vec<&mut usize> {
    match node {
        SpecialArithmeticNode::IntegerPolynomialIdentity { bounds, .. }
        | SpecialArithmeticNode::IntegerCastIdentity { bounds, .. }
        | SpecialArithmeticNode::UnsignedSumBound { bounds, .. }
        | SpecialArithmeticNode::SignedDefined { bounds, .. } => bounds.iter_mut().collect(),
        SpecialArithmeticNode::PointerTranslation {
            relation, bounds, ..
        } => std::iter::once(relation).chain(bounds.iter_mut()).collect(),
        SpecialArithmeticNode::PointerAlignment { premise, .. } => premise.iter_mut().collect(),
        SpecialArithmeticNode::PointerWordEquality {
            relation,
            alignments,
            ..
        } => std::iter::once(relation)
            .chain(alignments.iter_mut())
            .collect(),
        SpecialArithmeticNode::PointerWordFromAlignment { alignments, .. } => {
            alignments.iter_mut().collect()
        }
        SpecialArithmeticNode::FloatReflexive { finite, .. }
        | SpecialArithmeticNode::FloatBound {
            premise: finite, ..
        } => vec![finite],
    }
}

/// The certificate's premises narrowed to those its nodes cite, in their
/// original order, with the nodes renumbered to match. The planner offers
/// every candidate fact; a certificate that listed the unused ones would
/// require each to be exactly available again when it is rechecked, though
/// the proof never depends on them.
fn cited_premises_only(
    premises: &[SyntaxProposition],
    mut nodes: Vec<SpecialArithmeticNode>,
) -> (Vec<SyntaxProposition>, Vec<SpecialArithmeticNode>) {
    let mut cited = vec![false; premises.len()];
    for node in &mut nodes {
        for index in cited_premise_indices(node) {
            if let Some(flag) = cited.get_mut(*index) {
                *flag = true;
            }
        }
    }
    let mut renumbered = vec![None; premises.len()];
    let mut kept = Vec::new();
    for (index, premise) in premises.iter().enumerate() {
        if cited[index] {
            renumbered[index] = Some(kept.len());
            kept.push(premise.clone());
        }
    }
    for node in &mut nodes {
        for index in cited_premise_indices(node) {
            if let Some(Some(new)) = renumbered.get(*index) {
                *index = *new;
            }
        }
    }
    (kept, nodes)
}

/// For a goal `to_integer((T)x) == to_integer(x)`, either side first, the
/// first premises `lo <= to_integer(x)` and `to_integer(x) <= hi`, as written
/// or as a native comparison's Integer reading, with constant endpoints
/// inside `T`'s range. A widening of a narrow binder `x` instead cites the
/// range facts `x`'s introduction filed, matched exactly as filed.
fn cast_identity_bounds(goal: &Proposition, premises: &[Proposition]) -> Option<Vec<usize>> {
    use crate::kernel::IntegerTerm;
    use crate::kernel::machine_integer::conversion::{cast_operands, narrow_widening};
    let Some((crate::kernel::IntegerComparisonOperator::Equal, [a, b], true)) =
        &goal.written_integer_comparison()
    else {
        return None;
    };
    // Both sides of a cast identity are observations: `cast_operands`
    // keeps only candidates `cast` accepts, and `cast` and
    // `narrow_widening` need an observation on each side. A side that is
    // not one gives no identity.
    let (observed, original) = [(a, b), (b, a)]
        .into_iter()
        .filter_map(|(observed, original)| {
            Some((
                IntegerTerm::Machine(observed.machine()?),
                original.machine()?,
            ))
        })
        .find(|(observed, original)| {
            let original = IntegerTerm::Machine(original.clone());
            narrow_widening(observed, &original) || cast_operands(observed).contains(&original)
        })?;
    // The identity's destination is the format of the observation's value
    // reading (rule W), as `integer_cast_identity` checks it.
    let IntegerTerm::Machine(machine) = observed.value_read() else {
        return None;
    };
    let (min, max) = machine.ty().format().bounds();
    let bound = |lower: bool| {
        premises.iter().position(|premise| {
            // A bound with an exact native spelling is filed natively, as
            // `x <= 4294967295u64`; its Integer reading is the bound.
            let readings =
                crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(premise);
            std::iter::once(premise).chain(&readings).any(|reading| {
                let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [left, right], true)) = &reading.written_integer_comparison() else {
                    return false;
                };
                let (endpoint, operand) = if lower { (left, right) } else { (right, left) };
                operand.machine().as_ref() == Some(&original)
                    && endpoint.as_constant().is_some_and(|endpoint| {
                        if lower {
                            endpoint >= &min
                        } else {
                            endpoint <= &max
                        }
                    })
            })
        })
    };
    Some(vec![bound(true)?, bound(false)?])
}

fn is_positive_alignment(p: &Proposition) -> bool {
    matches!(p, Proposition::ConditionIs(condition, true) if alignment_shape(condition).is_some())
}

fn alignment_is_relevant(
    alignment: &Proposition,
    relation: &Proposition,
    goal: &Proposition,
) -> bool {
    let Proposition::ConditionIs(condition, true) = alignment else {
        return false;
    };
    let Some((pointer, _)) = alignment_shape(condition) else {
        return false;
    };
    proposition_mentions_pointer(relation, pointer) || proposition_mentions_pointer(goal, pointer)
}

fn proposition_mentions_pointer(
    proposition: &Proposition,
    target: &crate::kernel::Address,
) -> bool {
    let mut pending = vec![proposition];
    let mut shared_seen = std::collections::HashSet::new();
    while let Some(current) = pending.pop() {
        match current {
            Proposition::ConditionIs(condition, _) => {
                if let Some(view) =
                    crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                        condition.producer_view(),
                    )
                {
                    for operand in &view.operands {
                        let mut terms = vec![Operand::word(operand.operand_view())];
                        while let Some(term) = terms.pop() {
                            if let Operand::Float(Float::Shared(root))
                            | Operand::Word(Word::Shared(root)) = term
                                && !shared_seen.insert(root.id())
                            {
                                continue;
                            }
                            if crate::instrumentation::deadline_exceeded_with_work(1) {
                                return false;
                            }
                            if term.mentions_pointer(target, &mut terms) {
                                return true;
                            }
                        }
                    }
                }
            }
            Proposition::And(left, right)
            | Proposition::Or(left, right)
            | Proposition::Implies(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            Proposition::Not(body) => pending.push(body),
            _ => {}
        }
    }
    false
}

fn bounded_address_equal(left: &SharedAddress, right: &SharedAddress) -> bool {
    if !bounded_pointer_work(left) || !bounded_pointer_work(right) || left.atom() != right.atom() {
        return false;
    }
    let mut pending = vec![(left.offset(), right.offset())];
    while let Some((left, right)) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return false;
        }
        match (left.node(), right.node()) {
            (Offset::Constant(a), Offset::Constant(b)) => {
                if a != b {
                    return false;
                }
            }
            (Offset::Variable(a), Offset::Variable(b)) => {
                if a != b {
                    return false;
                }
            }
            (Offset::Add([a, b]), Offset::Add([c, d])) => {
                pending.push((a, c));
                pending.push((b, d));
            }
            (
                Offset::Int32Scaled {
                    value: a,
                    byte_width: aw,
                },
                Offset::Int32Scaled {
                    value: b,
                    byte_width: bw,
                },
            )
            | (
                Offset::Int64Scaled {
                    value: a,
                    byte_width: aw,
                    ..
                },
                Offset::Int64Scaled {
                    value: b,
                    byte_width: bw,
                    ..
                },
            ) => {
                if aw != bw || !bounded_term_equal(Operand::word(a.into()), Operand::word(b.into()))
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}
fn is_alignment_goal(p: &Proposition) -> bool {
    matches!(p, Proposition::ConditionIs(condition, _) if alignment_shape(condition).is_some())
}
fn is_pointer_relation(p: &Proposition) -> bool {
    matches!(p, Proposition::ConditionIs(field, true) if field.is_pointer_equality())
}
fn is_signed_scalar_bound(p: &Proposition) -> bool {
    matches!(p.machine_comparison_kind(), Some((MachineIntegerType::Int32, relation, true)) if relation != CompareRelation::Equal)
}
/// A scalar bound a pointer translation may cite.
fn is_pointer_translation_bound(p: &Proposition) -> bool {
    is_signed_scalar_bound(p) || is_unsigned64_bound(p)
}
/// An unsigned 64-bit order, which bounds a `uint64` index.
fn is_unsigned64_bound(p: &Proposition) -> bool {
    matches!(p.machine_comparison_kind(), Some((MachineIntegerType::UInt64, relation, true)) if relation != CompareRelation::Equal)
}
fn is_bitvector64_equality(p: &Proposition) -> bool {
    word_comparison_truth(p) == Some(true)
}
fn is_bitvector64_goal(p: &Proposition) -> bool {
    word_comparison_truth(p).is_some()
}
fn word_comparison_truth(p: &Proposition) -> Option<bool> {
    let Proposition::ConditionIs(condition, truth) = p else {
        return None;
    };
    let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
        condition.producer_view(),
    )?;
    (matches!(
        view.format,
        MachineIntegerType::Int64 | MachineIntegerType::UInt64
    ) && view.relation == CompareRelation::Equal)
        .then_some(*truth != view.negated)
}
/// Alignment equalities are evidence, not the recorded tagged-word relation.
fn is_word_equality(p: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, _) = p else {
        return false;
    };
    word_comparison_truth(p) == Some(true) && alignment_shape(condition).is_none()
}
fn float_finite_premise(goal: &Proposition, premises: &[Proposition]) -> Option<usize> {
    let Proposition::ConditionIs(condition, _) = goal else {
        return None;
    };
    let (format, _, [left, right]) = condition.operand_view().float_comparison()?;
    let expression = Operand::float(left);
    if !bounded_term_equal(expression, Operand::float(right)) {
        return None;
    }
    premises.iter().position(|premise| {
        if !charge_proposition(premise) {
            return false;
        }
        let Proposition::ConditionIs(field, true) = premise else {
            return false;
        };
        let Some((ty, FloatClassification::Finite, operand)) =
            field.operand_view().float_classification()
        else {
            return false;
        };
        ty == format && bounded_term_equal(Operand::float(operand), expression)
    })
}

fn charge_proposition(proposition: &Proposition) -> bool {
    if crate::instrumentation::deadline_exceeded_with_work(1) {
        return false;
    }
    let Proposition::ConditionIs(condition, _) = proposition else {
        return true;
    };
    if let Some((format, relation, _)) = proposition.machine_comparison_kind() {
        if format == MachineIntegerType::Int32
            || matches!(
                format,
                MachineIntegerType::UInt32 | MachineIntegerType::Int64
            ) && relation == CompareRelation::Equal
        {
            return condition
                .producer_view()
                .comparison()
                .is_some_and(|(_, _, [left, right])| {
                    bounded_term_work(Operand::word(left))
                        && bounded_term_work(Operand::word(right))
                });
        }
        return true;
    }
    let view = condition.operand_view();
    match view.pointer_equality() {
        Some(PointerEquality::Offset([left, right])) => {
            return bounded_offset_work(left) && bounded_offset_work(right);
        }
        Some(PointerEquality::Address([left, right])) => {
            return bounded_pointer_work(left) && bounded_pointer_work(right);
        }
        _ => {}
    }
    if let Some(float) = view.float_predicate() {
        return float
            .operands()
            .all(|operand| bounded_term_work(Operand::float(operand)));
    }
    true
}

fn bounded_offset_work(root: &SharedAddressOffset) -> bool {
    let mut pending = vec![root];
    let mut count = 0usize;
    while let Some(offset) = pending.pop() {
        count = count.saturating_add(1);
        if count > 256 || crate::instrumentation::deadline_exceeded_with_work(1) {
            return false;
        }
        match offset.node() {
            Offset::Add([left, right]) => {
                pending.push(left);
                pending.push(right);
            }
            Offset::Int32Scaled { value, .. } | Offset::Int64Scaled { value, .. }
                if !bounded_term_work(Operand::word(value.into())) =>
            {
                return false;
            }
            _ => {}
        }
    }
    true
}

#[derive(Clone, Copy)]
enum Operand<'a> {
    Word(Word<'a>),
    Float(Float<'a>),
}

impl<'a> Operand<'a> {
    fn float(value: Float<'a>) -> Self {
        match value.scalar_operand() {
            Ok(value) => Self::Float(value),
            Err(word) => Self::word(word),
        }
    }

    fn word(word: Word<'a>) -> Self {
        word.float_operation().map_or(Self::Word(word), Self::Float)
    }

    fn numeric(root: &'a crate::kernel::KernelTerm) -> Self {
        Float::from_shared(root).map_or_else(|| Self::word(Word::Shared(root)), Self::float)
    }

    fn mentions_pointer(self, target: &crate::kernel::Address, pending: &mut Vec<Self>) -> bool {
        match self {
            Self::Float(value) => {
                if let Some((_, children)) = value.binary() {
                    pending.extend(children.map(Self::float));
                } else if let Some(child) = value.negate() {
                    pending.push(Self::float(child));
                } else if let Some(child) = value.conversion().and_then(|source| source.shared()) {
                    pending.push(Self::numeric(child));
                }
            }
            Self::Word(word) => {
                if let Some((_, _, children)) = word.binary() {
                    pending.extend(children.map(Self::word));
                } else if let Some(address) = word.integer_address() {
                    return bounded_address_equal(address, target.shared());
                } else if let Some((_, arguments)) = word.word_call() {
                    pending.extend(arguments.iter().map(Self::word));
                }
            }
        }
        false
    }

    fn read(
        self,
    ) -> Option<(
        &'a crate::kernel::ProgramPoint,
        &'a crate::kernel::Address,
        crate::kernel::LoadKind,
    )> {
        match self {
            Self::Word(word) => word.written_read_parts(),
            Self::Float(Float::Shared(root)) => root.float_read_parts(),
            _ => None,
        }
    }

    fn literal(self) -> Option<(MachineIntegerType, u128)> {
        match self {
            Self::Word(word) => word.written_literal_bits(),
            Self::Float(value) => value.literal(),
        }
    }

    fn variable(self) -> Option<crate::kernel::Variable> {
        match self {
            Self::Word(word) => word.variable().copied(),
            Self::Float(value) => value.variable(),
        }
    }
}

fn arithmetic_children(word: Word<'_>) -> Option<[Word<'_>; 2]> {
    use MachineBinaryOp::*;
    let (format, op, children) = word.binary()?;
    matches!(
        (format, op),
        (
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            Add | Subtract | Multiply
        ) | (
            MachineIntegerType::UInt64,
            Add | Subtract | Multiply | Divide | Remainder | BitwiseAnd | BitwiseOr
        )
    )
    .then_some(children)
}

fn truncated(word: Word<'_>) -> Option<Word<'_>> {
    let (crate::kernel::MachineCastSpelling::UInt32From64, _, _, value) = word.cast()? else {
        return None;
    };
    Some(value)
}

const MAX_TERM_WORK: usize = 256;

fn bounded_term_work(root: Operand<'_>) -> bool {
    let mut pending = vec![root];
    let mut count = 0;
    while let Some(term) = pending.pop() {
        count += 1;
        if count > MAX_TERM_WORK || crate::instrumentation::deadline_exceeded_with_work(1) {
            return false;
        }
        if let Some((_, pointer, _)) = term.read() {
            if !bounded_pointer_work(pointer.shared()) {
                return false;
            }
        } else if let Operand::Word(word) = term {
            if let Some(children) = arithmetic_children(word) {
                pending.extend(children.map(Operand::word));
            } else if let Some(child) = truncated(word) {
                pending.push(Operand::word(child));
            } else if let Some(pointer) = word.integer_address() {
                if !bounded_offset_work(pointer.offset())
                    || !bounded_address_base_work(pointer.atom())
                {
                    return false;
                }
            }
        }
    }
    true
}

fn bounded_pointer_work(pointer: &SharedAddress) -> bool {
    bounded_address_base_work(pointer.atom()) && bounded_offset_work(pointer.offset())
}

fn bounded_address_base_work(block: &crate::kernel::AddressBase) -> bool {
    let size = match block {
        crate::kernel::AddressBase::Concrete(name) | crate::kernel::AddressBase::Function(name) => {
            name.len()
        }
        crate::kernel::AddressBase::StringLiteral { identity, bytes } => {
            identity.payload_bytes().saturating_add(bytes.len())
        }
        _ => 1,
    };
    size <= 256 && !crate::instrumentation::deadline_exceeded_with_work(size.max(1))
}

fn same_literal((af, a): (MachineIntegerType, u128), (bf, b): (MachineIntegerType, u128)) -> bool {
    use MachineIntegerType::*;
    match (af, bf) {
        (Int32 | UInt32, Int32 | UInt32) => constant_u32(a) == constant_u32(b),
        (Int64, Int64) => constant_i64(a) == constant_i64(b),
        (UInt64, UInt64) => constant_u64(a) == constant_u64(b),
        _ => false,
    }
}

// Compare only the syntax supported by the planner. Even identical roots
// must pay for every occurrence and pass the same operation restrictions.
fn bounded_term_equal(left: Operand<'_>, right: Operand<'_>) -> bool {
    let mut pending = vec![(left, right)];
    let mut count = 0;
    while let Some((left, right)) = pending.pop() {
        count += 1;
        if count > MAX_TERM_WORK || crate::instrumentation::deadline_exceeded_with_work(1) {
            return false;
        }
        if let (Some((lm, lp, lk)), Some((rm, rp, rk))) = (left.read(), right.read()) {
            if lm != rm || lk != rk || !bounded_address_equal(lp.shared(), rp.shared()) {
                return false;
            }
            continue;
        }
        if let (Some(a), Some(b)) = (left.literal(), right.literal()) {
            if !same_literal(a, b) {
                return false;
            }
            continue;
        }
        if let (Some(a), Some(b)) = (left.variable(), right.variable()) {
            if a != b {
                return false;
            }
            continue;
        }
        match (left, right) {
            (Operand::Float(a), Operand::Float(b)) => {
                if let (Some(x), Some(y)) = (a.conversion(), b.conversion()) {
                    if a.format() != b.format() || x.source_type() != y.source_type() {
                        return false;
                    }
                    let (Some(x), Some(y)) = (x.shared(), y.shared()) else {
                        return false;
                    };
                    pending.push((Operand::numeric(x), Operand::numeric(y)));
                    continue;
                }
                let (Some((op, x)), Some((other, y))) = (a.binary(), b.binary()) else {
                    return false;
                };
                if a.format() != b.format() || op != other {
                    return false;
                }
                pending.extend(x.map(Operand::float).into_iter().zip(y.map(Operand::float)));
            }
            (Operand::Word(a), Operand::Word(b)) => {
                if let (Some(x), Some(y)) = (truncated(a), truncated(b)) {
                    pending.push((Operand::word(x), Operand::word(y)));
                } else if let (Some((name, x)), Some((other, y))) = (a.word_call(), b.word_call()) {
                    if name != other || x.len() != y.len() || x.len() > MAX_TERM_WORK - count {
                        return false;
                    }
                    pending.extend(x.iter().map(Operand::word).zip(y.iter().map(Operand::word)));
                } else {
                    use MachineBinaryOp::*;
                    let (Some((af, ao, x)), Some((bf, bo, y))) = (a.binary(), b.binary()) else {
                        return false;
                    };
                    if (af, ao) != (bf, bo)
                        || !matches!(
                            (af, ao),
                            (MachineIntegerType::Int32, Add | Subtract | Multiply)
                                | (
                                    MachineIntegerType::UInt64,
                                    Add | Subtract | Multiply | BitwiseAnd | BitwiseOr
                                )
                        )
                    {
                        return false;
                    }
                    pending.extend(x.map(Operand::word).into_iter().zip(y.map(Operand::word)));
                }
            }
            _ => return false,
        }
    }
    true
}

fn alignment_shape(
    condition: &crate::kernel::StoredConditionTerm,
) -> Option<(&crate::kernel::Address, u64)> {
    crate::kernel::proof::arithmetic_special::checked_pointer_alignment(condition)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{int32_literal, int32_variable};
    use crate::kernel::{
        ComparisonOperator as KernelComparisonOperator, KernelFloatType, KernelTerm, KernelType,
        StoredConditionTerm, Variable,
    };

    const FORMAT: KernelFloatType = KernelFloatType::Float32;

    fn float_var(index: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(FORMAT.program_type()), Variable(index))
    }

    fn predicate(root: KernelTerm) -> Proposition {
        Proposition::condition_is(StoredConditionTerm::from_root(root).unwrap(), true)
    }

    fn reflexive(value: &KernelTerm) -> Proposition {
        predicate(
            KernelTerm::float_compare(
                FORMAT,
                KernelComparisonOperator::Equal,
                [value.clone(), value.clone()],
            )
            .unwrap(),
        )
    }

    fn finite(value: KernelTerm) -> Proposition {
        predicate(KernelTerm::float_classify(FORMAT, FloatClassification::Finite, value).unwrap())
    }

    fn bound(value: usize) -> SyntaxProposition {
        SyntaxProposition::Comparison {
            left: SyntaxTerm::IntegerLiteral("0".to_string()),
            operator: ComparisonOperator::LessEqual,
            right: SyntaxTerm::IntegerLiteral(value.to_string()),
        }
    }

    #[test]
    fn certificates_keep_only_the_premises_their_nodes_cite() {
        let premises = (0..6).map(bound).collect::<Vec<_>>();
        let goal = bound(99);
        let nodes = vec![
            SpecialArithmeticNode::PointerTranslation {
                relation: 4,
                bounds: vec![1, 4],
                result: goal.clone(),
            },
            SpecialArithmeticNode::SignedDefined {
                width: crate::kernel::SignedDefinedWidth::Int32,
                bounds: vec![1],
                result: goal.clone(),
            },
            SpecialArithmeticNode::PointerAlignment {
                premise: None,
                result: goal.clone(),
            },
        ];
        let (kept, nodes) = cited_premises_only(&premises, nodes);
        assert_eq!(kept, vec![bound(1), bound(4)]);
        assert_eq!(
            nodes,
            vec![
                SpecialArithmeticNode::PointerTranslation {
                    relation: 1,
                    bounds: vec![0, 1],
                    result: goal.clone(),
                },
                SpecialArithmeticNode::SignedDefined {
                    width: crate::kernel::SignedDefinedWidth::Int32,
                    bounds: vec![0],
                    result: goal.clone(),
                },
                SpecialArithmeticNode::PointerAlignment {
                    premise: None,
                    result: goal,
                },
            ]
        );
    }

    #[test]
    fn comparison_charging_rejects_an_oversized_machine_operand() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut term = int32_variable(1);
        for depth in 1..=300 {
            term = crate::kernel::test_terms::int32_add(term, int32_literal(1));
            if matches!(depth, 127 | 128 | 300) {
                let condition = crate::kernel::test_terms::root_condition::written_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [&term, &int32_literal(0)],
                );
                let proposition = Proposition::condition_is(condition, true);
                let before = crate::kernel::KernelTermExport::machine_export_count();
                assert_eq!(charge_proposition(&proposition), depth == 127);
                assert_eq!(
                    crate::kernel::KernelTermExport::machine_export_count(),
                    before
                );
            }
        }
    }

    #[test]
    fn float_equality_counts_occurrences_without_exporting_shared_operations() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut term = float_var(1);
        for depth in 1..=8 {
            term = KernelTerm::float_binary(
                FORMAT,
                crate::kernel::FloatBinaryOperator::Add,
                [term.clone(), term],
            )
            .unwrap();
            let goal = reflexive(&term);
            let premises = [finite(term.clone())];
            let before = crate::kernel::KernelTermExport::float_export_count();
            let plan = plan_special_arithmetic(&goal, &premises);
            assert_eq!(plan.is_some(), depth <= 7);
            assert_eq!(
                crate::kernel::KernelTermExport::float_export_count(),
                before
            );
        }
    }

    #[test]
    fn finite_conversion_uses_the_first_matching_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(crate::kernel::SymbolicMemory::new());
        let pointer = crate::kernel::Address::symbolic(Variable(71202));
        let converted = |address| {
            let read = crate::kernel::test_terms::int32_read(
                crate::kernel::ProgramPoint::at(&memory),
                address,
            );
            KernelTerm::float_convert(FORMAT, MachineIntegerType::Int32.program_type(), read)
                .unwrap()
        };
        let value = converted(pointer.clone());
        let goal = reflexive(&value);
        let premises = [
            finite(converted(pointer.offset_by_bytes(4))),
            finite(value.clone()),
            finite(value),
        ];
        let before = crate::kernel::KernelTermExport::float_export_count();
        let plan = plan_special_arithmetic(&goal, &premises).unwrap();
        assert!(matches!(
            plan.nodes[0],
            KernelNode::FloatReflexive { finite: 1, .. }
        ));
        assert_eq!(
            crate::kernel::KernelTermExport::float_export_count(),
            before
        );
    }

    #[test]
    fn finite_candidate_scan_charges_unrelated_premises() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = float_var(2);
        let goal = reflexive(&value);
        let mut premises = (0..64)
            .map(|i| {
                Proposition::condition_is(
                    StoredConditionTerm::written_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [&int32_variable(100 + i), &int32_literal(i as u32)].map(Word::Shared),
                    ),
                    true,
                )
            })
            .collect::<Vec<_>>();
        premises.push(finite(value));
        let plan = plan_special_arithmetic(&goal, &premises).expect("finite plan");
        assert!(matches!(
            plan.nodes[0],
            KernelNode::FloatReflexive { finite: 64, .. }
        ));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/checking/special_arithmetic_planner/tests.rs");
}
