//! Structural index keys for persistent checked proof facts.
//!
//! MemoryState-blind keys select a small set of potentially transportable facts.
//! A key match is never proof authority: the checked state bridge still
//! validates every selected candidate.

use crate::kernel::LoadKind;
use crate::kernel::MachineUnaryOp;
#[cfg(test)]
use crate::kernel::StoredConditionTerm;
use crate::kernel::{
    Address, AddressBase, AddressOffset, BitvectorBinaryOp, BitvectorComparisonOp,
    BitvectorUnaryOp, ComparisonOperator, FloatClassification, MemoryRange, Proposition, Variable,
};
use crate::kernel::{
    AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, IntegerComparisonOperator, IntegerTerm,
    KernelTerm, KernelTermNode, MachineIntegerType, ProgramType, ProgramValue,
    PureFunctionArgument, Resource, SharedIntegerTerm, SharedMemory, Sort, Term,
};
#[cfg(test)]
use crate::kernel::{CompareRelation, Pointer};
use crate::kernel::{IntegerFoldNode, IntegerNode};
use crate::kernel::{OffsetTree, OffsetView};
use crate::kernel::{constant_i64, constant_u32, constant_u64};
use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Weak};

#[cfg(test)]
thread_local! {
    static ALPHA_PROPOSITION_KEY_VISITS: std::cell::Cell<usize> = const {
        std::cell::Cell::new(0)
    };
}

#[cfg(test)]
pub(crate) fn reset_alpha_proposition_key_visits() {
    ALPHA_PROPOSITION_KEY_VISITS.with(|visits| visits.set(0));
}

#[cfg(test)]
pub(crate) fn alpha_proposition_key_visits() -> usize {
    ALPHA_PROPOSITION_KEY_VISITS.with(std::cell::Cell::get)
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum MemoryErasedPropositionKey {
    Condition(MemoryErasedConditionKey, bool),
    Implies(Box<Self>, Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
    MemorySeparate(
        Box<MemoryErasedMemoryRangeKey>,
        Box<MemoryErasedMemoryRangeKey>,
    ),
    Exact(Proposition),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct MemoryErasedMemoryRangeKey {
    block: AddressBase,
    offset: MemoryErasedAddressOffsetKey,
    start: MemoryErasedBitvectorKey,
    end: MemoryErasedBitvectorKey,
    wide: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum MemoryErasedConditionKey {
    PointerEqual(MemoryErasedPointerKey, MemoryErasedPointerKey),
    AlgebraicEqual(Box<AlgebraicTerm>, Box<AlgebraicTerm>),
    Constant(bool),
    Variable(Variable),
    Comparison(
        BitvectorComparisonOp,
        MemoryErasedBitvectorKey,
        MemoryErasedBitvectorKey,
    ),
    Float32(MemoryErasedFloatConditionKey),
    Float64(MemoryErasedFloatConditionKey),
    AddressOffsetEqual(MemoryErasedAddressOffsetKey, MemoryErasedAddressOffsetKey),
    AddressEqual(MemoryErasedAddressKey, MemoryErasedAddressKey),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum MemoryErasedFloatConditionKey {
    Comparison {
        operator: ComparisonOperator,
        left: MemoryErasedBitvectorKey,
        right: MemoryErasedBitvectorKey,
    },
    Classification {
        classification: FloatClassification,
        value: MemoryErasedBitvectorKey,
    },
    Identity {
        left: MemoryErasedBitvectorKey,
        right: MemoryErasedBitvectorKey,
    },
}

mod fold_keys;
pub(super) use fold_keys::alpha_equivalent as retained_folds_alpha_equivalent;
pub(super) use fold_keys::integer_key as retained_integer_fold_alpha_key;
mod match_keys;
mod memory_operands;
mod pointer_keys;
use memory_operands::MemoryErasedBitvectorKey;
use pointer_keys::Canonical;

pub(crate) fn clear_state_operand_keys() {
    memory_operands::clear();
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct MemoryErasedPointerKey {
    address: MemoryErasedAddressKey,
    provenance: MemoryErasedAddressKey,
    bounds_owner: Option<MemoryErasedAddressKey>,
    bounds: Option<(MemoryErasedAddressKey, MemoryErasedBitvectorKey)>,
    bounds_known: bool,
    /// A wide pointer's element count.
    count: crate::kernel::PointerMetadataKey<MemoryErasedBitvectorKey>,
}

impl MemoryErasedPointerKey {
    fn requires_checked_match(&self) -> bool {
        self.address.requires_checked_match()
            || self.provenance.requires_checked_match()
            || self
                .bounds_owner
                .as_ref()
                .is_some_and(MemoryErasedAddressKey::requires_checked_match)
            || self.bounds.as_ref().is_some_and(|(start, width)| {
                start.requires_checked_match() || width.requires_checked_match()
            })
            || self
                .count
                .0
                .as_ref()
                .is_some_and(MemoryErasedBitvectorKey::requires_checked_match)
    }
}

#[cfg(test)]
fn memory_erased_pointer_key(pointer: &Pointer) -> MemoryErasedPointerKey {
    MemoryErasedPointerKey {
        address: memory_erased_address_key(pointer.address()),
        provenance: memory_erased_address_key(pointer.provenance()),
        bounds_owner: if pointer.bounds_are_known() {
            None
        } else {
            pointer.bounds_owner().map(memory_erased_address_key)
        },
        bounds: pointer.bounds().map(|bounds| {
            (
                memory_erased_address_key(bounds.start()),
                memory_operands::operand(crate::kernel::MachineOperandView::Shared(bounds.width())),
            )
        }),
        bounds_known: pointer.bounds_are_known(),
        count: crate::kernel::PointerMetadataKey(pointer.element_count().map(|count| {
            memory_operands::operand(crate::kernel::MachineOperandView::Shared(count))
        })),
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct MemoryErasedAddressKey {
    base: MemoryErasedAddressBaseKey,
    offset: Box<MemoryErasedAddressOffsetKey>,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum MemoryErasedAddressBaseKey {
    Exact(AddressBase),
    Read(Box<MemoryErasedAddressKey>),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum MemoryErasedAddressOffsetNode {
    Add(MemoryErasedAddressOffsetKey, MemoryErasedAddressOffsetKey),
    Int32Scaled {
        value: MemoryErasedBitvectorKey,
        byte_width: i64,
    },
    Int64Scaled {
        value: MemoryErasedBitvectorKey,
        byte_width: i64,
        unsigned: bool,
    },
    Exact(AddressOffset),
}

impl MemoryErasedPropositionKey {
    /// Index facts whose keys erase read states or address-origin
    /// annotations. Sharing a key selects candidates; the checked matcher
    /// still establishes their semantic identity.
    pub(crate) fn requires_checked_match(&self) -> bool {
        match self {
            Self::Condition(condition, _) => condition.requires_checked_match(),
            Self::Implies(left, right) | Self::And(left, right) | Self::Or(left, right) => {
                left.requires_checked_match() || right.requires_checked_match()
            }
            Self::Not(body) => body.requires_checked_match(),
            Self::MemorySeparate(left, right) => {
                let side = |key: &MemoryErasedMemoryRangeKey| {
                    key.offset.requires_checked_match()
                        || key.start.requires_checked_match()
                        || key.end.requires_checked_match()
                };
                side(left) || side(right)
            }
            Self::Exact(_) => false,
        }
    }
}

impl MemoryErasedConditionKey {
    fn requires_checked_match(&self) -> bool {
        match self {
            Self::AlgebraicEqual(_, _) => false,
            Self::PointerEqual(left, right) => {
                left.requires_checked_match() || right.requires_checked_match()
            }
            Self::Comparison(_, left, right) => {
                left.requires_checked_match() || right.requires_checked_match()
            }
            Self::Float32(condition) | Self::Float64(condition) => {
                condition.requires_checked_match()
            }
            Self::AddressOffsetEqual(left, right) => {
                left.requires_checked_match() || right.requires_checked_match()
            }
            Self::AddressEqual(left, right) => {
                left.requires_checked_match() || right.requires_checked_match()
            }
            Self::Constant(_) | Self::Variable(_) => false,
        }
    }
}

impl MemoryErasedFloatConditionKey {
    fn requires_checked_match(&self) -> bool {
        match self {
            Self::Identity { left, right } | Self::Comparison { left, right, .. } => {
                left.requires_checked_match() || right.requires_checked_match()
            }
            Self::Classification { value, .. } => value.requires_checked_match(),
        }
    }
}

impl MemoryErasedAddressKey {
    fn requires_checked_match(&self) -> bool {
        matches!(self.base, MemoryErasedAddressBaseKey::Read(_))
            || self.offset.requires_checked_match()
    }
}

type MemoryErasedAddressOffsetKey = Canonical<MemoryErasedAddressOffsetNode>;
type AlphaAddressOffsetKey = Canonical<AlphaPointerOffsetNode>;

impl MemoryErasedAddressOffsetNode {
    fn requires_checked_match(&self) -> bool {
        match self {
            Self::Add(left, right) => {
                left.requires_checked_match() || right.requires_checked_match()
            }
            Self::Int32Scaled { value, .. } | Self::Int64Scaled { value, .. } => {
                value.requires_checked_match()
            }
            Self::Exact(_) => false,
        }
    }
}

pub(crate) fn memory_erased_proposition_key(
    proposition: &Proposition,
) -> MemoryErasedPropositionKey {
    enum Frame<'a> {
        Visit(&'a Proposition),
        BuildImplies,
        BuildAnd,
        BuildOr,
        BuildNot,
    }

    if !matches!(
        proposition,
        Proposition::Implies(_, _)
            | Proposition::And(_, _)
            | Proposition::Or(_, _)
            | Proposition::Not(_)
    ) {
        return memory_erased_proposition_key_one(proposition);
    }

    let mut frames = vec![Frame::Visit(proposition)];
    let mut values = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Visit(proposition) => match proposition {
                Proposition::Implies(left, right) => {
                    frames.push(Frame::BuildImplies);
                    frames.push(Frame::Visit(right));
                    frames.push(Frame::Visit(left));
                }
                Proposition::And(left, right) => {
                    frames.push(Frame::BuildAnd);
                    frames.push(Frame::Visit(right));
                    frames.push(Frame::Visit(left));
                }
                Proposition::Or(left, right) => {
                    frames.push(Frame::BuildOr);
                    frames.push(Frame::Visit(right));
                    frames.push(Frame::Visit(left));
                }
                Proposition::Not(body) => {
                    frames.push(Frame::BuildNot);
                    frames.push(Frame::Visit(body));
                }
                proposition => values.push(memory_erased_proposition_key_one(proposition)),
            },
            Frame::BuildImplies => {
                let right = values.pop().expect("the implication consequent is keyed");
                let left = values.pop().expect("the implication antecedent is keyed");
                values.push(MemoryErasedPropositionKey::Implies(
                    Box::new(left),
                    Box::new(right),
                ));
            }
            Frame::BuildAnd => {
                let right = values.pop().expect("the conjunction right side is keyed");
                let left = values.pop().expect("the conjunction left side is keyed");
                values.push(MemoryErasedPropositionKey::And(
                    Box::new(left),
                    Box::new(right),
                ));
            }
            Frame::BuildOr => {
                let right = values.pop().expect("the disjunction right side is keyed");
                let left = values.pop().expect("the disjunction left side is keyed");
                values.push(MemoryErasedPropositionKey::Or(
                    Box::new(left),
                    Box::new(right),
                ));
            }
            Frame::BuildNot => {
                let body = values.pop().expect("the negated proposition is keyed");
                values.push(MemoryErasedPropositionKey::Not(Box::new(body)));
            }
        }
    }
    values.pop().expect("the root proposition is keyed")
}

fn memory_erased_proposition_key_one(proposition: &Proposition) -> MemoryErasedPropositionKey {
    use crate::kernel::machine_integer::comparison::{
        native_comparison_from_integer_operands, retained_integer_observation_comparison,
        written_integer_comparison,
    };
    if let Proposition::ConditionIs(condition, value) = proposition
        && let Some(root) = condition.root()
        && let KernelTermNode::IntegerCompare {
            operator,
            arguments,
        } = root.node()
        && let Some(view) = retained_integer_observation_comparison(*operator, arguments, *value)
    {
        return view.map_or_else(
            || MemoryErasedPropositionKey::Exact(proposition.clone()),
            state_observation_key,
        );
    }
    match proposition {
        Proposition::ConditionIs(condition, value)
            if let Some((operator, operands)) =
                written_integer_comparison(condition.operand_view()) =>
        {
            native_comparison_from_integer_operands(operator, operands.each_ref(), *value)
                .map(state_observation_key)
                .unwrap_or_else(|| MemoryErasedPropositionKey::Exact(proposition.clone()))
        }
        // `Bool` values have no state-blind key yet: they are filed
        // exactly until their checked memory bridge has a structural view.
        Proposition::ConditionIs(condition, _)
            if matches!(
                condition.operand_view().root().node(),
                crate::kernel::KernelTermNode::PointerTermEqual { .. }
            ) || condition.operand_view().is_bool_value_form()
                && condition.operand_view().variable().is_none() =>
        {
            MemoryErasedPropositionKey::Exact(proposition.clone())
        }
        Proposition::ConditionIs(condition, value) => MemoryErasedPropositionKey::Condition(
            memory_erased_boolean_operand_key(condition.operand_view()),
            *value,
        ),
        Proposition::Implies(left, right) => MemoryErasedPropositionKey::Implies(
            Box::new(memory_erased_proposition_key(left)),
            Box::new(memory_erased_proposition_key(right)),
        ),
        Proposition::And(left, right) => MemoryErasedPropositionKey::And(
            Box::new(memory_erased_proposition_key(left)),
            Box::new(memory_erased_proposition_key(right)),
        ),
        Proposition::Or(left, right) => MemoryErasedPropositionKey::Or(
            Box::new(memory_erased_proposition_key(left)),
            Box::new(memory_erased_proposition_key(right)),
        ),
        Proposition::Not(body) => {
            MemoryErasedPropositionKey::Not(Box::new(memory_erased_proposition_key(body)))
        }
        Proposition::ResourceSeparate { .. } if proposition.memory_separation().is_some() => {
            let (left, right) = proposition
                .memory_separation()
                .expect("the guard matched a memory separation");
            MemoryErasedPropositionKey::MemorySeparate(
                memory_erased_memory_range_key(left),
                memory_erased_memory_range_key(right),
            )
        }
        proposition => MemoryErasedPropositionKey::Exact(proposition.clone()),
    }
}

fn memory_erased_memory_range_key(range: &MemoryRange) -> Box<MemoryErasedMemoryRangeKey> {
    Box::new(MemoryErasedMemoryRangeKey {
        block: range.base().base.clone(),
        offset: memory_erased_address_offset_key(&range.base().offset),
        start: memory_operands::operand(range.retained_bounds().0.operand_view()),
        end: memory_operands::operand(range.retained_bounds().1.operand_view()),
        // One untyped term can bound a range of either kind, and the two
        // are different ranges.
        wide: range.has_wide_bounds(),
    })
}

/// Candidate identity for a legacy nonoverflow premise, read from retained
/// query operands. Matching this key alone never supplies memory authority.
pub(super) fn memory_erased_nonoverflow_key(
    query: &crate::kernel::machine_integer::definedness::OverflowQueryView,
) -> MemoryErasedPropositionKey {
    MemoryErasedPropositionKey::Condition(
        MemoryErasedConditionKey::Comparison(
            BitvectorComparisonOp::Overflows(query.format, query.operation_kind()),
            memory_operands::operand(query.operands[0].operand_view()),
            memory_operands::operand(query.operands[1].operand_view()),
        ),
        false,
    )
}

pub(super) fn state_observation_key(
    view: crate::kernel::machine_integer::comparison::NativeComparisonView<'_>,
) -> MemoryErasedPropositionKey {
    use crate::kernel::CompareRelation as R;
    use crate::kernel::machine_integer::Relation;
    let (relation, truth) = match view.relation {
        Relation::Equal => (R::Equal, true),
        Relation::NotEqual => (R::Equal, false),
        Relation::Less => (R::LessThan, true),
        Relation::LessEqual => (R::LessEqual, true),
    };
    MemoryErasedPropositionKey::Condition(
        memory_erased_comparison_key(
            view.format,
            relation,
            view.operands
                .each_ref()
                .map(|operand| operand.operand_view()),
        ),
        truth,
    )
}

fn memory_erased_comparison_key(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> MemoryErasedConditionKey {
    use crate::kernel::machine_integer::comparison::{FactOperand, fact_operand_identity};
    let (format, operands) = fact_operand_identity(format, relation, operands);
    let [left, right] = operands.map(|operand| match operand {
        FactOperand::Term(term) => memory_operands::operand(term),
        FactOperand::Value(value) => memory_operands::fact_literal(format, value),
    });
    MemoryErasedConditionKey::Comparison(
        BitvectorComparisonOp::Compare(format, relation),
        left,
        right,
    )
}

fn memory_erased_boolean_operand_key(
    condition: crate::kernel::BooleanOperandView<'_>,
) -> MemoryErasedConditionKey {
    if let Some(value) = condition.constant() {
        return MemoryErasedConditionKey::Constant(value);
    }
    if let Some(variable) = condition.variable() {
        return MemoryErasedConditionKey::Variable(*variable);
    }
    if let Some((format, relation, operands)) = condition.comparison() {
        let operands = operands.map(|operand| match operand {
            crate::kernel::MachineOperandView::Shared(root)
                if let Some(input) = root.written_machine_input() =>
            {
                crate::kernel::MachineOperandView::Old(input)
            }
            _ => operand,
        });
        return memory_erased_comparison_key(format, relation, operands);
    }
    if let Some((format, operation, [a, b])) = condition.overflow() {
        return MemoryErasedConditionKey::Comparison(
            BitvectorComparisonOp::Overflows(format, operation),
            memory_operands::operand(a),
            memory_operands::operand(b),
        );
    }
    if let Some([a, b]) = condition.pointer_offsets() {
        return MemoryErasedConditionKey::AddressOffsetEqual(
            pointer_keys::state_offset(&a),
            pointer_keys::state_offset(&b),
        );
    }
    if let Some([a, b]) = condition.pointer_values() {
        return MemoryErasedConditionKey::PointerEqual(
            pointer_keys::recorded_value(&a),
            pointer_keys::recorded_value(&b),
        );
    }
    if let Some([a, b]) = condition.pointer_addresses() {
        return MemoryErasedConditionKey::AddressEqual(
            pointer_keys::state_address(&a),
            pointer_keys::state_address(&b),
        );
    }
    if let Some([left, right]) = condition.written_algebraic_equality() {
        return MemoryErasedConditionKey::AlgebraicEqual(
            Box::new(left.clone()),
            Box::new(right.clone()),
        );
    }
    let predicate = condition
        .float_predicate()
        .expect("Integer comparisons and Boolean value expressions use exact keys");
    let (format, key) = match predicate {
        crate::kernel::FloatCondition::Identity { left, right } => (
            left.format(),
            MemoryErasedFloatConditionKey::Identity {
                left: memory_operands::float(left),
                right: memory_operands::float(right),
            },
        ),
        crate::kernel::FloatCondition::Comparison {
            operator,
            left,
            right,
        } => (
            left.format(),
            MemoryErasedFloatConditionKey::Comparison {
                operator,
                left: memory_operands::float(left),
                right: memory_operands::float(right),
            },
        ),
        crate::kernel::FloatCondition::Classification {
            classification,
            value,
        } => (
            value.format(),
            MemoryErasedFloatConditionKey::Classification {
                classification,
                value: memory_operands::float(value),
            },
        ),
    };
    match format {
        crate::kernel::KernelFloatType::Float32 => MemoryErasedConditionKey::Float32(key),
        crate::kernel::KernelFloatType::Float64 => MemoryErasedConditionKey::Float64(key),
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct FiniteFloatKey(ProgramType, MemoryErasedBitvectorKey);

impl FiniteFloatKey {
    pub(super) fn new(operand: crate::kernel::FloatOperandView<'_>) -> Self {
        Self(
            operand.format().program_type(),
            memory_operands::float(operand),
        )
    }
}

#[cfg(test)]
fn memory_erased_condition_key(condition: &StoredConditionTerm) -> MemoryErasedConditionKey {
    condition
        .operand_view()
        .pointer_equality()
        .expect("pointer equality")
        .with_written(|pair| match pair {
            crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
                MemoryErasedConditionKey::PointerEqual(
                    memory_erased_pointer_key(left),
                    memory_erased_pointer_key(right),
                )
            }

            crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
                MemoryErasedConditionKey::AddressOffsetEqual(
                    memory_erased_address_offset_key(left),
                    memory_erased_address_offset_key(right),
                )
            }
            crate::kernel::WrittenPointerEquality::Address([left, right]) => {
                MemoryErasedConditionKey::AddressEqual(
                    memory_erased_address_key(left),
                    memory_erased_address_key(right),
                )
            }
        })
}

thread_local! {
    static POINTER_READ_KEY_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

struct PointerReadKeyDepth(usize);
impl Drop for PointerReadKeyDepth {
    fn drop(&mut self) {
        POINTER_READ_KEY_DEPTH.with(|depth| depth.set(self.0));
    }
}

fn memory_erased_address_key(pointer: &Address) -> MemoryErasedAddressKey {
    let depth = POINTER_READ_KEY_DEPTH.with(|depth| depth.replace(depth.get() + 1));
    let _restore = PointerReadKeyDepth(depth);
    // This candidate key forgets states, never proof authority. Bound
    // registry expansion across both defining addresses and their offsets.
    let read = match &pointer.base {
        AddressBase::Load(_) if depth < 3 => {
            pointer.as_loaded_value().map(|read| read.defining_address)
        }
        AddressBase::Symbolic(variable) if depth < 3 => {
            crate::kernel::registered_load_for_variable(variable).map(|(_, source)| source)
        }
        _ => None,
    };
    MemoryErasedAddressKey {
        base: read
            .map(|source| {
                MemoryErasedAddressBaseKey::Read(Box::new(memory_erased_address_key(&source)))
            })
            .unwrap_or_else(|| MemoryErasedAddressBaseKey::Exact(pointer.base.clone())),
        offset: Box::new(memory_erased_address_offset_key(&pointer.offset)),
    }
}

fn memory_erased_address_offset_key(offset: &AddressOffset) -> MemoryErasedAddressOffsetKey {
    Canonical::new(match offset.view() {
        OffsetView::Add(left, right) => MemoryErasedAddressOffsetNode::Add(
            memory_erased_address_offset_key(left),
            memory_erased_address_offset_key(right),
        ),
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } => MemoryErasedAddressOffsetNode::Int32Scaled {
            value: memory_operands::operand(value.operand_view()),
            byte_width,
        },
        OffsetView::Int64Scaled {
            index: value,
            byte_width,
            unsigned,
        } => MemoryErasedAddressOffsetNode::Int64Scaled {
            value: memory_operands::operand(value.operand_view()),
            byte_width,
            unsigned,
        },
        OffsetView::Constant(_) | OffsetView::Variable(_) => {
            MemoryErasedAddressOffsetNode::Exact(offset.clone())
        }
    })
}

/// Alpha-invariant key for the quantified logical/condition fragment used by
/// checked premises. Bound variables use structural ordinals and free
/// variables retain their kernel identities. Raw bitvector loads outside a
/// loadability atom remain state-blind on this selection path, while a
/// `MemoryLoadable` atom retains the exact state that is part of its
/// checked premise.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct QuantifiedEquivalenceKey(AlphaPropositionKey);

/// Structural identity for a stated proposition.  Unlike the older
/// state-blind selection key, this key retains the identity of every
/// memory state named by a load.  Bound variables are represented by their
/// structural ordinal while free variables retain their kernel identity.
///
/// The key is intentionally private in shape: callers can use it for exact
/// indexed lookup, but cannot manufacture one without walking a checked
/// proposition through [`proposition_identity_key`].
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct PropositionIdentityKey(AlphaPropositionKey);

/// Candidate selector for pointer congruence. Pointer values are holes, but
/// their types and positions, other arguments, and memory versions remain in
/// the selector. It is a shallow fingerprint, never evidence: the consumer checks every
/// non-pointer argument exactly and every typed pointer through the graph.
pub(in crate::kernel) fn pointer_predicate_selector(proposition: &Proposition) -> Option<u64> {
    let Proposition::Predicate { name, arguments } = proposition else {
        return None;
    };
    let arguments = arguments
        .iter()
        .map(|argument| match argument {
            term_source_0 @ Term::ProgramValue(_)
                if let Some(ProgramValue::Pointer(pointer)) =
                    term_source_0.program_value_native() =>
            {
                Term::ProgramValue(
                    ProgramValue::typed_pointer(
                        crate::kernel::Address::null(),
                        pointer.program_type(),
                    )
                    .into(),
                )
            }
            other => other.clone(),
        })
        .collect();
    let key = proposition_identity_key(&Proposition::Predicate {
        name: name.clone(),
        arguments,
    })?;
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut hasher);
    Some(hasher.finish())
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaPropositionKey {
    EqualBitvector(AlphaMachineKey, AlphaMachineKey),
    EqualAlgebraic(AlphaAlgebraicKey, AlphaAlgebraicKey),
    Condition(AlphaConditionKey, bool),
    Predicate {
        name: String,
        arguments: Vec<AlphaPredicateArgumentKey>,
    },
    MemoryReadDefined {
        memory: AlphaStateKey,
        pointer: AlphaAddressKey,
        value_type: ProgramType,
    },
    MemoryLoadable {
        memory: AlphaStateKey,
        base: AlphaAddressKey,
        bytes: AlphaMachineKey,
        wide: bool,
    },
    ResourceContains(Box<Resource>, Box<Resource>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
    Implies(Box<Self>, Box<Self>),
    ForAll(Sort, Box<Self>),
    Exists(Sort, Box<Self>),
}

/// A predicate argument's bounded selector key. A `ExecutionState` uses its memory
/// identity to narrow the bucket; the final quantified-fact comparison also
/// checks its non-memory storage without copying the whole state into a key.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaPredicateArgumentKey {
    StateMemory(AlphaStateKey),
    Memory(AlphaStateKey),
    Value(AlphaProgramValueKey),
    Integer(AlphaIntegerKey),
    Algebraic(AlphaAlgebraicKey),
}

#[derive(Clone)]
pub(crate) struct IntegerConditionAlphaKey {
    key: AlphaPropositionKey,
    work_units: usize,
}

impl fmt::Debug for IntegerConditionAlphaKey {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.key.fmt(formatter)
    }
}

impl PartialEq for IntegerConditionAlphaKey {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for IntegerConditionAlphaKey {}

impl PartialOrd for IntegerConditionAlphaKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntegerConditionAlphaKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key.cmp(&other.key)
    }
}

impl Hash for IntegerConditionAlphaKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key.hash(state);
    }
}

impl IntegerConditionAlphaKey {
    pub(crate) fn fingerprint(&self) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.hash(&mut hasher);
        hasher.finish()
    }

    pub(crate) fn checked_fingerprint(&self) -> Option<u64> {
        if crate::instrumentation::deadline_exceeded_with_work(self.work_units) {
            return None;
        }
        Some(self.fingerprint())
    }

    pub(crate) fn checked_eq(&self, other: &Self) -> Option<bool> {
        if crate::instrumentation::deadline_exceeded_with_work(
            self.work_units.saturating_add(other.work_units),
        ) {
            return None;
        }
        Some(self == other)
    }
}

/// Backwards-compatible name for callers that only consume equality keys.
/// The underlying key is now shared by all root range-fold Integer
/// comparisons, so the persistent fact index can reuse the same checked,
/// state-aware alpha boundary for equality and inequality premises.
pub(crate) type IntegerEqualityAlphaKey = IntegerConditionAlphaKey;

/// Alpha key used by the checked fact index for root range-fold Integer
/// comparisons and conditional Integer equalities.
///
/// Integer range-fold binders and conditional terms are canonicalized by a
/// typed alpha environment.
/// Load-bearing C payloads retain their exact `SharedMemory` identities, so
/// this index is authoritative only for comparisons whose loads name the same
/// states. The entry point admits only a true Integer comparison with a
/// range-fold root or a true equality with a conditional root. Ordinary scalar
/// arithmetic comparisons remain on their exact certificate path.
pub(crate) fn integer_condition_alpha_key(
    proposition: &Proposition,
) -> Option<IntegerConditionAlphaKey> {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    // StoredConditionTerm imports every Integer comparison into a shared root.
    let (operator, arguments) = match condition.root()?.node() {
        KernelTermNode::IntegerCompare {
            operator,
            arguments,
        } => (operator, arguments),
        KernelTermNode::BoolCompare { arguments, .. }
            if arguments
                .iter()
                .any(|operand| matches!(operand.node(), KernelTermNode::Fold(_))) =>
        {
            return state_alpha_proposition_key(proposition)
                .map(|(key, work_units)| IntegerConditionAlphaKey { key, work_units });
        }
        _ => return None,
    };
    let range_fold = arguments
        .iter()
        .any(|operand| matches!(operand.node(), KernelTermNode::Fold(_)));
    let conditional_equality = *operator == IntegerComparisonOperator::Equal
        && arguments.iter().any(|operand| match operand.node() {
            KernelTermNode::If { .. } => true,
            KernelTermNode::MachineObservation { operand, .. } => {
                operand.has_machine_conditionals()
            }
            _ => false,
        });
    if !range_fold && !conditional_equality {
        return None;
    }
    if let Some(key) = fold_keys::unchanged_integer_comparison_key(*operator, arguments) {
        return Some(key);
    }
    if crate::instrumentation::deadline_exceeded_with_work(0) {
        return None;
    }
    if let Some(normalized) =
        super::term_rewrite::TermRewrite::retained_arithmetic_comparison(arguments)
        && let Some(key) = fold_keys::integer_comparison_key(*operator, &normalized, false)
    {
        return Some(key);
    }
    if crate::instrumentation::deadline_exceeded_with_work(0) {
        return None;
    }
    let comparison = super::term_rewrite::TermRewrite::arithmetic_comparison(proposition);
    if crate::instrumentation::deadline_exceeded() {
        return None;
    }
    state_alpha_proposition_key(comparison.as_ref().unwrap_or(proposition))
        .map(|(key, work_units)| IntegerConditionAlphaKey { key, work_units })
}

/// Alpha key used by equality-specific callers. Keep this narrow wrapper so
/// equality normalization does not accidentally start accepting inequalities
/// as rewrite premises.
pub(crate) fn integer_equality_alpha_key(
    proposition: &Proposition,
) -> Option<IntegerEqualityAlphaKey> {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    let KernelTermNode::IntegerCompare {
        operator: IntegerComparisonOperator::Equal,
        ..
    } = condition.root()?.node()
    else {
        return None;
    };
    integer_condition_alpha_key(proposition)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaVariableKey {
    Bound(usize),
    Free(Variable),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaBitvectorKey {
    ThreadHandle(crate::kernel::ThreadHandleId),
    AlgebraicMatch(Box<AlphaAlgebraicKey>, Vec<match_keys::Arm>),
    Constant(u32),
    Int64Constant(i64),
    UInt64Constant(u64),
    MachineIntegerConstant(crate::kernel::MachineIntegerConstant),
    Variable(AlphaVariableKey),
    RangeFold {
        start: Box<AlphaMachineKey>,
        end: Box<AlphaMachineKey>,
        initial: Box<AlphaMachineKey>,
        body: Box<AlphaMachineKey>,
    },
    Load(Box<AlphaAddressKey>, LoadKind),
    IndexedLoad(AlphaStateKey, Box<AlphaAddressKey>, LoadKind),
    RegisteredLoad(AlphaRegisteredLoadId),
    Address(Box<AlphaAddressKey>),
    IntegerToMachine(MachineIntegerType, AlphaIntegerKey),
    BoolCast(MachineIntegerType, Box<AlphaConditionKey>),
    /// A slice application's count, keyed by its application's call.
    PureApplicationCount {
        name: String,
        arguments: Vec<AlphaPureFunctionArgumentKey>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaPureFunctionArgumentKey {
    Value(AlphaProgramValueKey),
    Integer(AlphaIntegerKey),
    Algebraic(AlphaAlgebraicKey),
    ArrayRef {
        /// None for an array read at no state.
        memory: Option<AlphaStateKey>,
        pointer: AlphaProgramValueKey,
        element_type: ProgramType,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaProgramValueKey {
    Void,
    /// A value of a specification type, keyed as the algebraic term it is.
    Parameter(Box<AlphaAlgebraicKey>),
    Scalar(ProgramType, AlphaMachineKey),
    Pointer {
        pointer: AlphaAddressKey,
        provenance: AlphaAddressKey,
        bounds_known: bool,
        bounds_owner: Option<AlphaAddressKey>,
        /// The subobject bounds' start key and byte width.
        bounds: Option<(AlphaAddressKey, AlphaMachineKey)>,
        /// A wide pointer's element count.
        count: crate::kernel::PointerMetadataKey<AlphaMachineKey>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaAlgebraicKey {
    Variable(crate::kernel::AlgebraicType, AlphaVariableKey),
    Constructor {
        algebraic_type: crate::kernel::AlgebraicType,
        variant: String,
        fields: Vec<AlphaAlgebraicValueKey>,
    },
    /// A function's algebraic result, such as the slice a library iterator
    /// yields at an index: a binder among its arguments renames.
    PureFunctionApplication {
        algebraic_type: crate::kernel::AlgebraicType,
        name: String,
        arguments: Vec<AlphaPureFunctionArgumentKey>,
    },
    /// A library value read from memory, such as a borrowed Rust iterator:
    /// keyed by the scalar load at the same memory and address, exactly as
    /// that load is.
    MemoryLoad {
        algebraic_type: crate::kernel::AlgebraicType,
        carrier: AlphaBitvectorKey,
    },
    /// An algebraic-valued match, each arm keyed under its own binders.
    Match {
        algebraic_type: crate::kernel::AlgebraicType,
        scrutinee: Box<AlphaAlgebraicKey>,
        arms: Vec<match_keys::Arm<AlphaAlgebraicKey>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaAlgebraicValueKey {
    Program(AlphaProgramValueKey),
    Integer(AlphaIntegerKey),
    Algebraic(AlphaAlgebraicKey),
}

/// O(1) identity for a retained memory state.
///
/// A same-arena `(arena, id)` pair is the exact identity assigned by the
/// immutable memory arena.  Handles are retained so the identity cannot be
/// observed after its backing state has been dropped.  Cross-arena
/// states deliberately compare unequal: structural equality there would
/// scan the complete memory, so the exact authority falls back to its normal
/// proof path instead of consulting unrelated heap/history state.
/// What an alpha state key compares by: a memory's identity in its arena,
/// or the version that names a read.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum AlphaStateIdentity {
    Memory((u32, u32)),
    Read(crate::kernel::program_point::ReadKey),
}

#[derive(Clone)]
struct AlphaStateKey {
    key: AlphaStateIdentity,
    _state: SharedMemory,
}

impl AlphaStateKey {
    fn new(retained_state: &SharedMemory) -> Self {
        Self {
            key: AlphaStateIdentity::Memory(retained_state.arena_id()),
            _state: retained_state.clone(),
        }
    }
}

impl fmt::Debug for AlphaStateKey {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut key = formatter.debug_tuple("AlphaStateKey");
        key.field(&self.key);
        key.finish()
    }
}

impl PartialEq for AlphaStateKey {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for AlphaStateKey {}

impl PartialOrd for AlphaStateKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AlphaStateKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key.cmp(&other.key)
    }
}

impl Hash for AlphaStateKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key.hash(state);
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaPointerOffsetNode {
    Constant(i64),
    Variable(AlphaVariableKey),
    Add(AlphaAddressOffsetKey, AlphaAddressOffsetKey),
    RegisteredLoad(AlphaRegisteredLoadId),
    Int32Scaled {
        value: Canonical<AlphaMachineKey>,
        byte_width: i64,
    },
    Int64Scaled {
        value: Canonical<AlphaMachineKey>,
        byte_width: i64,
        unsigned: bool,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaAddressBaseKey {
    ReferenceCarrier(
        std::sync::Arc<crate::kernel::BindingName>,
        crate::kernel::LocalStorageInstance,
    ),
    AggregateReturn(u64),
    ContractResult,
    ContractException,
    StaticObject(crate::kernel::StaticBindingId),
    AutomaticLocal(
        crate::kernel::LocalBindingId,
        crate::kernel::LocalStorageInstance,
    ),
    Concrete(String),
    StringLiteral {
        identity: crate::kernel::StringLiteralId,
        bytes: Vec<u8>,
    },
    Function(String),
    FunctionSymbolic(AlphaVariableKey),
    ExternalArgument,
    ExternalObject(AlphaVariableKey),
    Symbolic(AlphaVariableKey),
    Load(crate::kernel::Load),
    /// A slice read's data pointer, keyed by its load.
    SliceData(crate::kernel::Load),
    /// A pointer loaded from memory is its own block, named by the load
    /// variable; like a load at an offset position, it is keyed by the
    /// state and address it reads, so a binder inside that address
    /// renames.
    RegisteredLoad(AlphaRegisteredLoadId),
    /// A pointer read named by its `Load`, keyed like
    /// `RegisteredLoad` by the state and address it reads; a distinct
    /// variant so it never meets a scalar load's key.
    LoadedRead(AlphaRegisteredLoadId),
    Heap(u64),
    Temporary(u64),
    /// A function's pointer result, such as a slice's data pointer: a binder
    /// among its arguments renames.
    PureFunctionApplication {
        name: String,
        arguments: Vec<AlphaPureFunctionArgumentKey>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct AlphaAddressKey {
    base: AlphaAddressBaseKey,
    offset: AlphaAddressOffsetKey,
}

/// A compact reference to one live canonical registered-load node. The node
/// owns its state and its immediate pointer descriptor, while nested load
/// references own only their child nodes. This makes each key retain exactly
/// the reachable load DAG; the process-local interner stores weak records and
/// cannot keep unrelated states alive after their keys are dropped.
#[derive(Clone)]
struct AlphaRegisteredLoadId(Arc<AlphaRegisteredLoadRecord>);

impl AlphaRegisteredLoadId {
    fn id(&self) -> u64 {
        self.0.id
    }
}

impl fmt::Debug for AlphaRegisteredLoadId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("AlphaRegisteredLoadId")
            .field(&self.id())
            .finish()
    }
}

impl PartialEq for AlphaRegisteredLoadId {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl Eq for AlphaRegisteredLoadId {}

impl PartialOrd for AlphaRegisteredLoadId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AlphaRegisteredLoadId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}

impl Hash for AlphaRegisteredLoadId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id().hash(state);
    }
}

struct AlphaRegisteredLoadRecord {
    id: u64,
    interner: Arc<std::sync::Mutex<AlphaRegisteredLoadInterner>>,
    fingerprint: u64,
    retained_state: AlphaStateKey,
    pointer: AlphaAddressKey,
    decoding: AlphaLoadDecoding,
}

/// How a registered-load node is read. A pointer load is keyed by its load
/// alone, its read key and cell (`design/loads.md`, "Terms"): the type that
/// decodes it is no part of it, and it is never an integer read of its cell.
/// An integer or float read keeps its kind.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum AlphaLoadDecoding {
    Pointer,
    Read(LoadKind),
}

/// Weak entries by descriptor fingerprint. A record removes its own entry
/// when it dies, so interning one load costs only its own bucket and never
/// revisits records that an unrelated proof's memos keep alive.
struct AlphaRegisteredLoadInterner {
    buckets: HashMap<u64, Vec<Weak<AlphaRegisteredLoadRecord>>>,
}

impl Drop for AlphaRegisteredLoadRecord {
    fn drop(&mut self) {
        // The only holder of the lock is an intern call on this thread, which
        // drops no last reference while holding it; if another thread's drop
        // races one, the dead entry stays until that bucket is next interned,
        // which retains only live candidates.
        //
        // This charges no work: records also drop while thread-local memo
        // tables are destroyed, after the instrumentation tables are gone,
        // and the scan is of the bucket this record's intern already paid
        // to scan.
        let Ok(mut interner) = self.interner.try_lock() else {
            return;
        };
        let Some(bucket) = interner.buckets.get_mut(&self.fingerprint) else {
            return;
        };
        bucket.retain(|candidate| candidate.strong_count() != 0);
        if bucket.is_empty() {
            interner.buckets.remove(&self.fingerprint);
        }
    }
}

thread_local! {
    static ALPHA_REGISTERED_LOAD_INTERNER:
        std::cell::RefCell<Weak<std::sync::Mutex<AlphaRegisteredLoadInterner>>> =
            const { std::cell::RefCell::new(Weak::new()) };
}

static NEXT_ALPHA_REGISTERED_LOAD_ID: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(1);

fn alpha_registered_load_interner() -> Option<Arc<std::sync::Mutex<AlphaRegisteredLoadInterner>>> {
    ALPHA_REGISTERED_LOAD_INTERNER.with(|cell| {
        if let Some(interner) = cell.borrow().upgrade() {
            return Some(interner);
        }
        let interner = Arc::new(std::sync::Mutex::new(AlphaRegisteredLoadInterner {
            buckets: HashMap::new(),
        }));
        *cell.borrow_mut() = Arc::downgrade(&interner);
        Some(interner)
    })
}

fn alpha_registered_load_descriptor_fingerprint(
    retained_state: &AlphaStateKey,
    pointer: &AlphaAddressKey,
    decoding: AlphaLoadDecoding,
) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    retained_state.hash(&mut hasher);
    pointer.hash(&mut hasher);
    decoding.hash(&mut hasher);
    hasher.finish()
}

fn intern_alpha_registered_load(
    interner: &Arc<std::sync::Mutex<AlphaRegisteredLoadInterner>>,
    retained_state: AlphaStateKey,
    pointer: AlphaAddressKey,
    decoding: AlphaLoadDecoding,
) -> Option<AlphaRegisteredLoadId> {
    let fingerprint =
        alpha_registered_load_descriptor_fingerprint(&retained_state, &pointer, decoding);
    let mut interner_state = interner.lock().ok()?;
    let bucket = interner_state.buckets.entry(fingerprint).or_default();
    if crate::instrumentation::deadline_exceeded_with_work(bucket.len().max(1)) {
        return None;
    }
    bucket.retain(|candidate| candidate.strong_count() != 0);
    for candidate in bucket.iter() {
        let Some(record) = candidate.upgrade() else {
            continue;
        };
        if record.retained_state == retained_state
            && record.pointer == pointer
            && record.decoding == decoding
        {
            return Some(AlphaRegisteredLoadId(record));
        }
    }
    let id = NEXT_ALPHA_REGISTERED_LOAD_ID
        .fetch_update(
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |value| value.checked_add(1),
        )
        .ok()?;
    let record = Arc::new(AlphaRegisteredLoadRecord {
        id,
        interner: interner.clone(),
        fingerprint,
        retained_state,
        pointer,
        decoding,
    });
    bucket.push(Arc::downgrade(&record));
    Some(AlphaRegisteredLoadId(record))
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaConditionKey {
    AlgebraicEqual(Box<AlphaAlgebraicKey>, Box<AlphaAlgebraicKey>),
    PointerEqual(Box<AlphaProgramValueKey>, Box<AlphaProgramValueKey>),
    Constant(bool),
    Variable(AlphaVariableKey),
    Overflow(
        MachineIntegerType,
        crate::kernel::OverflowOperation,
        AlphaMachineKey,
        AlphaMachineKey,
    ),
    AddressOffsetEqual(AlphaAddressOffsetKey, AlphaAddressOffsetKey),
    AddressEqual(AlphaAddressKey, AlphaAddressKey),
    IntegerComparison(IntegerComparisonOperator, AlphaIntegerKey, AlphaIntegerKey),
    MachineComparison(MachineIntegerType, u8, AlphaMachineKey, AlphaMachineKey),
    /// The `Bool` value forms (Stage 5).
    BoolApplication {
        name: String,
        arguments: Vec<AlphaPureFunctionArgumentKey>,
    },
    BoolIf(Box<Self>, Box<Self>, Box<Self>),
    BoolEqual(Box<Self>, Box<Self>),
}

/// A locally interned DAG: equal repeated children are visited once and never
/// copied into a tree. Leaf keys preserve the existing binder/load authority.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct AlphaMachineKey {
    nodes: Vec<AlphaMachineNode>,
    root: usize,
}
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaCallArgument {
    Scalar(ProgramType, usize),
    Other(Box<AlphaPureFunctionArgumentKey>),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaMachineNode {
    Leaf(AlphaBitvectorKey),
    MixedCall(String, Vec<AlphaCallArgument>),
    WordCall(String, Vec<usize>),
    FloatNegate(ProgramType, usize),
    FloatConversion(ProgramType, ProgramType, usize),
    If(Box<AlphaConditionKey>, [usize; 2]),
    Binary(
        MachineIntegerType,
        crate::kernel::MachineBinaryOp,
        [usize; 2],
    ),
    Unary(MachineIntegerType, MachineUnaryOp, usize),
    Cast(u8, MachineIntegerType, MachineIntegerType, usize),
}

fn alpha_machine_key<const ALLOW_LOADS: bool>(
    view: crate::kernel::MachineOperandView<'_>,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaMachineKey> {
    use crate::kernel::primitives::MachineCallWords;
    use crate::kernel::{KernelTermNode as N, MachineOperandView as V, WrittenWordSlot as Slot};

    #[derive(Default)]
    struct Index {
        shared: HashMap<u64, usize>,
        ids: HashMap<AlphaMachineNode, usize>,
        nodes: Vec<AlphaMachineNode>,
    }

    impl Index {
        fn insert(&mut self, value: AlphaMachineNode) -> usize {
            if let Some(id) = self.ids.get(&value) {
                return *id;
            }
            let id = self.nodes.len();
            self.ids.insert(value.clone(), id);
            self.nodes.push(value);
            id
        }
    }

    // Calls share the same node table as arithmetic. A repeated argument
    // contributes an edge to the existing child, even inside a nested call.
    use crate::kernel::{ApplicationArgumentView as Argument, KernelType};

    // Machine and floating calls share the same argument language. Keep the
    // scalar edges in this index so two arguments can refer to one producer.
    enum Input<'a> {
        Argument(Argument<'a>),
        Root(&'a KernelTerm),
        Machine(&'a crate::kernel::SharedMachineIntegerTerm),
    }

    fn mixed<'a, const ALLOW_LOADS: bool>(
        name: &str,
        inputs: impl ExactSizeIterator<Item = Input<'a>>,
        bindings: &mut AlphaBindings,
        next_binder: &mut usize,
        index: &mut Index,
    ) -> Option<AlphaMachineNode> {
        alpha_work_checkpoint(bindings, 1)?;
        let mut arguments = Vec::with_capacity(inputs.len());
        let outer = *next_binder;
        for input in inputs {
            let input = match input {
                Input::Root(root) if let Some(slot) = root.written_scalar_slot() => {
                    Input::Argument(Argument::Scalar(slot))
                }
                Input::Root(root) if let Some(argument) = root.written_argument() => {
                    Input::Argument(Argument::Descriptor(argument))
                }
                other => other,
            };
            let scalar = match input {
                Input::Machine(value)
                | Input::Argument(Argument::Descriptor(PureFunctionArgument::SharedMachine(
                    value,
                ))) => Some((value.ty().program_type(), value.operand_view(), 1)),
                Input::Argument(Argument::Scalar(producer)) => {
                    retained_scalar(producer).map(|(ty, operand)| (ty, operand, 2))
                }
                Input::Argument(Argument::Descriptor(PureFunctionArgument::Value(value))) => {
                    program_scalar(value).map(|(ty, operand)| (ty, operand, 2))
                }
                Input::Root(root)
                    if let KernelType::Program(ty) = root.ty()
                        && (MachineIntegerType::from_program_type(*ty).is_some()
                            || crate::kernel::KernelFloatType::from_program_type(*ty)
                                .is_some()) =>
                {
                    Some((*ty, V::Shared(root), 2))
                }
                _ => None,
            };
            arguments.push(if let Some((ty, operand, units)) = scalar {
                alpha_work_checkpoint(bindings, units)?;
                AlphaCallArgument::Scalar(
                    ty,
                    node::<ALLOW_LOADS>(operand, bindings, next_binder, index)?,
                )
            } else {
                let key = match input {
                    Input::Argument(argument) => {
                        alpha_application_slot_key::<ALLOW_LOADS>(argument, bindings, next_binder)?
                    }
                    Input::Root(root) if root.ty() == &KernelType::Integer => {
                        alpha_work_checkpoint(bindings, 1)?;
                        AlphaPureFunctionArgumentKey::Integer(fold_keys::integer_operand_key(
                            root,
                            bindings,
                            next_binder,
                        )?)
                    }
                    Input::Root(root) => {
                        alpha_pure_function_argument_key_with_bindings::<ALLOW_LOADS>(
                            &crate::kernel::KernelTermExport::default()
                                .argument(root)
                                .ok()?,
                            bindings,
                            next_binder,
                        )?
                    }
                    Input::Machine(_) => unreachable!("scalar argument"),
                };
                AlphaCallArgument::Other(Box::new(key))
            });
        }
        *next_binder = outer;
        Some(AlphaMachineNode::MixedCall(name.to_owned(), arguments))
    }

    fn slot_id<const ALLOW_LOADS: bool>(
        slot: &Slot,
        bindings: &mut AlphaBindings,
        next_binder: &mut usize,
        index: &mut Index,
    ) -> Option<usize> {
        let key = match slot {
            Slot::Call(application) => {
                let (name, slots) = application.parts();
                call::<ALLOW_LOADS>(
                    name,
                    MachineCallWords::Written(slots),
                    bindings,
                    next_binder,
                    index,
                )?
            }
            Slot::MixedCall(application) => {
                use crate::kernel::ApplicationSlot;
                let (name, slots) = application.parts();
                let inputs = slots.iter().map(|slot| {
                    Input::Argument(match slot {
                        ApplicationSlot::Input(argument) => Argument::Descriptor(argument),
                        ApplicationSlot::Scalar { producer, .. } => Argument::Scalar(producer),
                    })
                });
                mixed::<ALLOW_LOADS>(name, inputs, bindings, next_binder, index)?
            }
            Slot::Float(root) => {
                return node::<ALLOW_LOADS>(V::Shared(root), bindings, next_binder, index);
            }
            Slot::Compound(word) => {
                return node::<ALLOW_LOADS>(
                    V::Shared(&word.argument_root()),
                    bindings,
                    next_binder,
                    index,
                );
            }
            Slot::Produced(_) | Slot::Leaf(..) => {
                return node::<ALLOW_LOADS>(slot.argument().1, bindings, next_binder, index);
            }
            Slot::Read(..)
            | Slot::Address(..)
            | Slot::BoolCast(..)
            | Slot::IntegerConversion(..) => {
                let outer = *next_binder;
                let leaf = alpha_written_word_slot_key::<ALLOW_LOADS>(slot, bindings, next_binder)?;
                *next_binder = outer;
                AlphaMachineNode::Leaf(leaf)
            }
        };
        Some(index.insert(key))
    }

    fn call<const ALLOW_LOADS: bool>(
        name: &str,
        words: MachineCallWords<'_>,
        bindings: &mut AlphaBindings,
        next_binder: &mut usize,
        index: &mut Index,
    ) -> Option<AlphaMachineNode> {
        alpha_work_checkpoint(bindings, 1)?;
        let mut arguments = Vec::with_capacity(words.len());
        for i in 0..words.len() {
            let id = match words.retained_word_slot(i) {
                Some(slot) => slot_id::<ALLOW_LOADS>(slot, bindings, next_binder, index)?,
                None => node::<ALLOW_LOADS>(words.get(i)?, bindings, next_binder, index)?,
            };
            arguments.push(id);
        }
        if let [input] = arguments.as_slice()
            && let Some((source, target)) =
                crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)
        {
            return Some(AlphaMachineNode::FloatConversion(source, target, *input));
        }
        Some(AlphaMachineNode::WordCall(name.to_owned(), arguments))
    }

    fn leaf<const ALLOW_LOADS: bool>(
        view: V<'_>,
        bindings: &mut AlphaBindings,
        next_binder: &mut usize,
    ) -> Option<AlphaBitvectorKey> {
        if let V::Shared(root) = view
            && let N::Match(matched) = root.node()
        {
            return match_keys::retained_machine::<ALLOW_LOADS>(matched, bindings, next_binder);
        }
        // A written input has an extra selection step. Shared counts,
        // folds and handles already paid for their producer in node().
        if matches!(view, V::Old(_)) {
            alpha_work_checkpoint(bindings, 1)?;
        }
        if let Some((accumulator, item, arguments)) = view.fold() {
            return fold_keys::machine_fold_key::<ALLOW_LOADS>(
                arguments,
                accumulator,
                item,
                bindings,
                next_binder,
            );
        }
        if let Some(application) = view.counted_application() {
            return alpha_application_count_key::<ALLOW_LOADS>(application, bindings, next_binder);
        }
        if let Some(id) = view.thread_handle() {
            return Some(AlphaBitvectorKey::ThreadHandle(id));
        }
        if matches!(view, V::Shared(_)) {
            alpha_work_checkpoint(bindings, 1)?;
        }
        match view {
            V::Old(_) => {
                if let Some((scrutinee, arms)) = view.written_match() {
                    return match_keys::machine::<ALLOW_LOADS>(
                        scrutinee,
                        arms,
                        bindings,
                        next_binder,
                    );
                }
                if let Some((point, address, kind)) = view.written_read_parts() {
                    return alpha_machine_read_key::<ALLOW_LOADS>(
                        point,
                        address,
                        kind,
                        bindings,
                        next_binder,
                    );
                }
            }
            V::Shared(root) => match root.node() {
                N::FloatLiteral { carrier, bits } => {
                    return alpha_machine_literal_key(
                        &crate::kernel::KernelMachineLiteral::from_term_bits(*carrier, *bits),
                    );
                }
                N::MemoryLoad { .. } => {
                    let (point, address, kind) = root.written_read_descriptor()?;
                    return alpha_machine_read_key::<ALLOW_LOADS>(
                        point,
                        &address,
                        kind,
                        bindings,
                        next_binder,
                    );
                }
                N::FloatRead(_) => {
                    let (point, address, kind) = root.float_read_parts()?;
                    return alpha_machine_read_key::<ALLOW_LOADS>(
                        point,
                        address,
                        kind,
                        bindings,
                        next_binder,
                    );
                }
                _ => {}
            },
        }
        if let Some((destination, operand)) = view.integer_conversion() {
            return Some(AlphaBitvectorKey::IntegerToMachine(
                destination,
                fold_keys::integer_operand_key(operand, bindings, next_binder)?,
            ));
        }
        if let Some((destination, guard)) = view.boolean_conversion() {
            return Some(AlphaBitvectorKey::BoolCast(
                destination,
                Box::new(alpha_condition_view_key::<ALLOW_LOADS>(
                    guard.producer_view(),
                    bindings,
                    next_binder,
                )?),
            ));
        }
        let address = match view {
            V::Shared(root) if let N::IntegerAddress { address, .. } = root.node() => {
                Some(address.written().ok()?)
            }
            V::Old(_) => view.written_integer_address(),
            _ => None,
        };
        if let Some(address) = address {
            return Some(AlphaBitvectorKey::Address(Box::new(
                alpha_pointer_key_with_bindings::<ALLOW_LOADS>(address, bindings, next_binder)?,
            )));
        }
        alpha_machine_scalar_key::<ALLOW_LOADS>(view, bindings, next_binder)
    }

    fn node<const ALLOW_LOADS: bool>(
        view: V<'_>,
        bindings: &mut AlphaBindings,
        next_binder: &mut usize,
        index: &mut Index,
    ) -> Option<usize> {
        use crate::kernel::FloatOperandView;
        let view = match view {
            V::Shared(root) => V::Shared(root.retained_observation_producer()),
            other => other,
        };
        let shared_id = match view {
            V::Shared(term) => Some(term.id()),
            V::Old(_) => None,
        };
        if let V::Shared(root) = view {
            if let Some(id) = index.shared.get(&root.id()) {
                return Some(*id);
            }
            let slot = match root.node() {
                N::MachineObservationInput { observation, .. } => observation.written_slot(),
                other => other.written_word_slot(),
            };
            if let Some(slot) = slot {
                if matches!(
                    slot,
                    Slot::Read(..)
                        | Slot::Address(..)
                        | Slot::BoolCast(..)
                        | Slot::IntegerConversion(..)
                        | Slot::MixedCall(_)
                        | Slot::Call(_)
                ) {
                    alpha_work_checkpoint(bindings, 1)?;
                }
                let id = slot_id::<ALLOW_LOADS>(slot, bindings, next_binder, index)?;
                index.shared.insert(root.id(), id);
                return Some(id);
            }
            if matches!(
                root.node(),
                N::CallArgument(_) | N::ObservedArgument(_) | N::NativeDescriptor(_)
            ) {
                let operand = if let Some(producer) = root.written_scalar_slot() {
                    retained_scalar(producer)?.1
                } else {
                    match root.written_argument()? {
                        PureFunctionArgument::Value(value) => program_scalar(value)?.1,
                        PureFunctionArgument::SharedMachine(machine) => machine.operand_view(),
                        _ => return None,
                    }
                };
                let id = node::<ALLOW_LOADS>(operand, bindings, next_binder, index)?;
                index.shared.insert(root.id(), id);
                return Some(id);
            }
        }
        alpha_work_checkpoint(bindings, 1)?;
        let mut child = |view| node::<ALLOW_LOADS>(view, bindings, next_binder, index);
        let value = if let V::Shared(root) = view
            && let N::FloatConvert {
                source,
                destination,
                operand,
            } = root.node()
        {
            AlphaMachineNode::FloatConversion(*source, *destination, child(V::Shared(operand))?)
        } else if let Some(operation) = match view {
            V::Shared(root)
                if matches!(root.node(), N::FloatNegate { .. } | N::FloatBinary { .. }) =>
            {
                FloatOperandView::from_shared(root)
            }
            V::Old(_) => view.float_operation(),
            _ => None,
        } {
            // This key admits unary floating negation only. A binary floating
            // operation still refuses the alpha route.
            let FloatOperandView::Shared(operand) = operation.negate()? else {
                unreachable!("retained floating operand")
            };
            AlphaMachineNode::FloatNegate(
                operation.format().program_type(),
                child(V::Shared(operand))?,
            )
        } else if let Some((name, arguments)) = view.mixed_call() {
            mixed::<ALLOW_LOADS>(
                name,
                arguments.map(Input::Argument),
                bindings,
                next_binder,
                index,
            )?
        } else if let V::Shared(root) = view
            && let N::FloatCall(call) = root.node()
        {
            let inputs = call
                .arguments
                .iter()
                .zip(&call.shared_machine_arguments)
                .map(|(root, carrier)| match carrier {
                    Some(machine) => Input::Machine(machine),
                    None => Input::Root(root),
                });
            mixed::<ALLOW_LOADS>(&call.name, inputs, bindings, next_binder, index)?
        } else if let V::Shared(root) = view
            && let N::Call { name, arguments } = root.node()
            && let KernelType::Program(ty) = root.ty()
            && MachineIntegerType::from_program_type(*ty).is_some()
        {
            mixed::<ALLOW_LOADS>(
                name,
                arguments.iter().map(Input::Root),
                bindings,
                next_binder,
                index,
            )?
        } else if let Some((name, words)) = view.word_call() {
            call::<ALLOW_LOADS>(name, words, bindings, next_binder, index)?
        } else if let Some((condition, [left, right])) = view.conditional_view() {
            let arms = [child(left)?, child(right)?];
            let outer_next_binder = *next_binder;
            let condition =
                alpha_condition_view_key::<ALLOW_LOADS>(condition, bindings, next_binder)?;
            *next_binder = outer_next_binder;
            AlphaMachineNode::If(Box::new(condition), arms)
        } else if let Some((format, operator, arguments)) = view.binary() {
            AlphaMachineNode::Binary(
                format,
                operator,
                [child(arguments[0])?, child(arguments[1])?],
            )
        } else if let Some((encoding, source, destination, operand)) = view.cast() {
            AlphaMachineNode::Cast(encoding as u8, source, destination, child(operand)?)
        } else if let Some((format, operator, operand)) = view.unary() {
            AlphaMachineNode::Unary(format, operator, child(operand)?)
        } else {
            let outer = *next_binder;
            let key = leaf::<ALLOW_LOADS>(view, bindings, next_binder)?;
            *next_binder = outer;
            AlphaMachineNode::Leaf(key)
        };
        let id = index.insert(value);
        if let Some(shared_id) = shared_id {
            index.shared.insert(shared_id, id);
        }
        Some(id)
    }
    let mut index = Index::default();
    let root = node::<ALLOW_LOADS>(view, bindings, next_binder, &mut index)?;
    Some(AlphaMachineKey {
        nodes: index.nodes,
        root,
    })
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct AlphaIntegerKey {
    nodes: Vec<AlphaIntegerNode>,
    root: usize,
}

/// Opaque, exact alpha identity for one root Integer range fold.
///
/// The inner node graph retains carrier-aware binders and, in the state
/// aware mode, the `SharedMemory` handles named by load-bearing C payloads.
/// Consumers may hash or compare this value, but cannot inspect or rebuild its
/// structural representation on an arithmetic hot path.
#[derive(Clone)]
pub(crate) struct IntegerFoldAlphaKey {
    key: AlphaIntegerKey,
    work_units: usize,
}

impl fmt::Debug for IntegerFoldAlphaKey {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.key.fmt(formatter)
    }
}

impl PartialEq for IntegerFoldAlphaKey {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for IntegerFoldAlphaKey {}

impl PartialOrd for IntegerFoldAlphaKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntegerFoldAlphaKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key.cmp(&other.key)
    }
}

impl Hash for IntegerFoldAlphaKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key.hash(state);
    }
}

impl IntegerFoldAlphaKey {
    pub(crate) fn fingerprint(&self) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.hash(&mut hasher);
        hasher.finish()
    }

    pub(crate) fn checked_fingerprint(&self) -> Option<u64> {
        if crate::instrumentation::deadline_exceeded_with_work(self.work_units) {
            return None;
        }
        Some(self.fingerprint())
    }

    pub(crate) fn checked_eq(&self, other: &Self) -> Option<bool> {
        if crate::instrumentation::deadline_exceeded_with_work(
            self.work_units.saturating_add(other.work_units),
        ) {
            return None;
        }
        Some(self == other)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaIntegerNode {
    Constant(BigInt),
    Variable(AlphaVariableKey),
    Machine(MachineIntegerType, AlphaMachineKey),
    Negate(usize),
    Binary {
        operator: IntegerTermBinaryOp,
        left: usize,
        right: usize,
    },
    RangeFold {
        index: AlphaIntegerRangeIndex,
        initial: usize,
        accumulator: usize,
        item: usize,
        body: usize,
    },
    /// An `Integer`-valued specification function applied to arguments,
    /// keyed like the machine-valued application in [`AlphaBitvectorKey`].
    PureFunctionApplication {
        name: String,
        arguments: Vec<AlphaPureFunctionArgumentKey>,
    },
    /// A conditional, keyed like the machine conditional in
    /// [`AlphaBitvectorKey`].
    If {
        condition: Box<AlphaConditionKey>,
        then_term: usize,
        else_term: usize,
    },
    /// An Integer-valued match, each arm's body keyed under its own binders.
    AlgebraicMatch {
        scrutinee: Box<AlphaAlgebraicKey>,
        arms: Vec<match_keys::Arm<usize>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum AlphaIntegerRangeIndex {
    Int32(AlphaMachineKey, AlphaMachineKey),
    UInt64(AlphaMachineKey, AlphaMachineKey),
    Integer(usize, usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum IntegerTermBinaryOp {
    Add,
    Subtract,
    Multiply,
    TruncatingQuotient,
    TruncatingRemainder,
}

#[cfg(test)]
fn alpha_integer_key(
    term: &IntegerTerm,
    bindings: &mut BTreeMap<Variable, usize>,
) -> Option<AlphaIntegerKey> {
    alpha_shared_integer_key(&term.clone().into(), bindings)
}

/// [`alpha_integer_key`] for a shared term, keyed from its root.
fn alpha_shared_integer_key(
    term: &crate::kernel::SharedIntegerTerm,
    bindings: &mut BTreeMap<Variable, usize>,
) -> Option<AlphaIntegerKey> {
    let mut environment = AlphaBindings {
        integer: bindings.clone(),
        bitvector: BTreeMap::new(),
        algebraic: BTreeMap::new(),
        integer_scope: 0,
        bitvector_scope: 0,
        next_scope_id: 1,
        state_aware: false,
        checked_state_binder: None,
        raw_state_load_seen: false,
        registered_load_stack: BTreeSet::new(),
        registered_load_memo: HashMap::new(),
        pointer_load_stack: BTreeSet::new(),
        pointer_load_memo: HashMap::new(),
        load_interner: None,
        work_units: 0,
    };
    let mut next_binder = environment
        .integer
        .values()
        .chain(environment.bitvector.values())
        .copied()
        .max()
        .map_or(0, |ordinal| ordinal.saturating_add(1));
    alpha_shared_integer_key_with_bindings(term, &mut environment, &mut next_binder)
}

/// Compare two Integer terms modulo the binders introduced by range folds.
///
/// This is deliberately a checked, memory-free comparison.  Free variables
/// retain their carrier and numeric identity, while Integer and machine item
/// binders are kept in separate alpha environments.  A caller that needs to
/// reason about a term outside this supported fragment receives `None` and
/// can continue through its ordinary proof path.
pub(crate) fn integer_terms_alpha_equivalent(
    left: &SharedIntegerTerm,
    right: &SharedIntegerTerm,
) -> Option<bool> {
    if matches!(left.node(), crate::kernel::IntegerNode::Fold(_))
        || matches!(right.node(), crate::kernel::IntegerNode::Fold(_))
    {
        let left_key = integer_fold_alpha_key(left)?;
        let right_key = integer_fold_alpha_key(right)?;
        return left_key.checked_eq(&right_key);
    }
    let left_key = alpha_shared_integer_key(left, &mut BTreeMap::new())?;
    let right_key = alpha_shared_integer_key(right, &mut BTreeMap::new())?;
    Some(left_key == right_key)
}

/// Build the exact state-aware alpha identity used by fold comparisons.
/// Only a root `IntegerTerm::RangeFold` is admitted; callers needing a larger
/// expression retain the ordinary proof path instead of treating a partial
/// key as authority.
pub(crate) fn integer_fold_alpha_key(term: &SharedIntegerTerm) -> Option<IntegerFoldAlphaKey> {
    if !matches!(term.as_ref(), IntegerTerm::RangeFold { .. }) {
        return None;
    }
    let mut environment = fold_keys::bindings();
    let mut next_binder = 0;
    alpha_shared_integer_key_with_bindings(term, &mut environment, &mut next_binder).map(|key| {
        IntegerFoldAlphaKey {
            key,
            work_units: environment.work_units,
        }
    })
}

/// Whether two int32 range-fold roots are alpha-equivalent: the fold alpha
/// identity [`fold_keys::alpha_equivalent`] gives every binder occurrence a
/// structural ordinal and every free occurrence its own identity, so a
/// variable bound in one fold never matches a free variable of the same id in
/// the other. `None` unless both roots are folds the key builder supports.
#[cfg(test)]
pub(crate) fn bitvector_folds_alpha_equivalent(
    left: &crate::kernel::KernelTerm,
    right: &crate::kernel::KernelTerm,
) -> Option<bool> {
    let (crate::kernel::KernelTermNode::Fold(left), crate::kernel::KernelTermNode::Fold(right)) =
        (left.node(), right.node())
    else {
        return None;
    };
    fold_keys::alpha_equivalent(left, right)
}

/// Compare outer operands using the caller's equality authority, then compare
/// bodies under their own binders at the right-hand fold's outer operands.
pub(crate) fn machine_folds_alpha_equivalent<'a, 'b>(
    left: crate::kernel::MachineOperandView<'a>,
    right: crate::kernel::MachineOperandView<'b>,
    mut equal_outer: impl FnMut(
        crate::kernel::MachineOperandView<'a>,
        crate::kernel::MachineOperandView<'b>,
    ) -> bool,
) -> Option<bool> {
    let (la, li, [left_start, left_end, left_initial, left_body]) = left.fold()?;
    let (ra, ri, [right_start, right_end, right_initial, right_body]) = right.fold()?;
    if !equal_outer(left_start, right_start)
        || !equal_outer(left_end, right_end)
        || !equal_outer(left_initial, right_initial)
    {
        return Some(false);
    }
    let key = |a, i, body| {
        let mut environment = fold_keys::bindings();
        let key = fold_keys::machine_fold_key::<false>(
            [right_start, right_end, right_initial, body],
            a,
            i,
            &mut environment,
            &mut 0,
        )?;
        Some((key, environment.work_units))
    };
    let (left, lw) = key(la, li, left_body)?;
    let (right, rw) = key(ra, ri, right_body)?;
    if crate::instrumentation::deadline_exceeded_with_work(lw.saturating_add(rw)) {
        return None;
    }
    Some(left == right)
}

struct AlphaBindings {
    algebraic: BTreeMap<Variable, usize>,
    integer: BTreeMap<Variable, usize>,
    bitvector: BTreeMap<Variable, usize>,
    integer_scope: u64,
    bitvector_scope: u64,
    next_scope_id: u64,
    state_aware: bool,
    checked_state_binder: Option<Variable>,
    raw_state_load_seen: bool,
    registered_load_stack: BTreeSet<Variable>,
    registered_load_memo: HashMap<(Variable, u64, u64, usize), (AlphaRegisteredLoadId, usize)>,
    pointer_load_stack: BTreeSet<crate::kernel::Load>,
    pointer_load_memo:
        HashMap<(crate::kernel::Load, u64, u64, usize), (AlphaRegisteredLoadId, usize)>,
    load_interner: Option<Arc<std::sync::Mutex<AlphaRegisteredLoadInterner>>>,
    work_units: usize,
}

fn alpha_retained_state_key(
    memory: &SharedMemory,
    bindings: &mut AlphaBindings,
) -> Option<AlphaStateKey> {
    if let Some(binder) = bindings.checked_state_binder {
        // This selected fast path handles one machine binder. Nested scopes
        // retain the existing structural matcher, including state substitution.
        if bindings.bitvector.len() != 1
            || !bindings.bitvector.contains_key(&binder)
            || !bindings.integer.is_empty()
            || !bindings.algebraic.is_empty()
        {
            return None;
        }
        alpha_work_checkpoint(bindings, 1)?;
        if crate::kernel::reasoning::indexed_memory_contains_variable(memory, binder)? {
            return None;
        }
    }
    Some(AlphaStateKey::new(memory))
}

fn alpha_read_state_key(
    point: &crate::kernel::ProgramPoint,
    bindings: &mut AlphaBindings,
) -> Option<AlphaStateKey> {
    let mut state = alpha_point_key(point, bindings)?;
    state.key = AlphaStateIdentity::Read(point.read_key());
    Some(state)
}

/// The key of a point a read or an array argument names. A point names a
/// place, not a term, so no binder occurs in it and it needs no binder check
/// (`design/point-named-reads.md`, 4g); a point that selects a version is
/// keyed by its read.
fn alpha_point_key(
    point: &crate::kernel::ProgramPoint,
    bindings: &mut AlphaBindings,
) -> Option<AlphaStateKey> {
    alpha_work_checkpoint(bindings, 1)?;
    let mut key = AlphaStateKey::new(&point.seen_memory());
    if point.read_version_id().is_some() {
        key.key = AlphaStateIdentity::Read(point.read_key());
    }
    Some(key)
}

fn alpha_work_checkpoint(bindings: &mut AlphaBindings, units: usize) -> Option<()> {
    bindings.work_units = bindings.work_units.saturating_add(units);
    let exhausted = if bindings.state_aware {
        crate::instrumentation::deadline_exceeded_with_work(units)
    } else {
        crate::instrumentation::record_deterministic_work(units);
        false
    };
    (!exhausted).then_some(())
}

fn alpha_integer_key_with_bindings(
    term: &IntegerTerm,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaIntegerKey> {
    alpha_shared_integer_key_with_bindings(&term.clone().into(), bindings, next_binder)
}

/// [`alpha_integer_key_with_bindings`] for a shared term, keyed from its
/// root without building or re-interning its native form.
fn alpha_shared_integer_key_with_bindings(
    term: &crate::kernel::SharedIntegerTerm,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaIntegerKey> {
    let mut nodes = Vec::new();
    let mut memo = HashMap::new();
    let root = alpha_integer_node(term, bindings, &mut memo, &mut nodes, next_binder)?;
    Some(AlphaIntegerKey { nodes, root })
}

fn alpha_integer_node(
    shared: &crate::kernel::SharedIntegerTerm,
    bindings: &mut AlphaBindings,
    memo: &mut HashMap<(u64, u64, u64), usize>,
    nodes: &mut Vec<AlphaIntegerNode>,
    next_binder: &mut usize,
) -> Option<usize> {
    let cache_key = (
        shared.id(),
        bindings.integer_scope,
        bindings.bitvector_scope,
    );
    if let Some(index) = memo.get(&cache_key) {
        return Some(*index);
    }
    alpha_work_checkpoint(bindings, 1)?;
    let node = match shared.node() {
        IntegerNode::Constant(value) => {
            alpha_work_checkpoint(bindings, (value.bits() as usize).saturating_add(1))?;
            AlphaIntegerNode::Constant(value.clone())
        }
        IntegerNode::Variable(variable) => {
            AlphaIntegerNode::Variable(alpha_variable_key::<false>(variable, &bindings.integer)?)
        }
        IntegerNode::Machine(value) => AlphaIntegerNode::Machine(
            value.ty(),
            alpha_machine_key::<false>(
                value.shared_operand().map_or_else(
                    || value.operand_view(),
                    crate::kernel::MachineOperandView::Shared,
                ),
                bindings,
                next_binder,
            )?,
        ),
        IntegerNode::Negate(value) => AlphaIntegerNode::Negate(alpha_integer_node(
            &value,
            bindings,
            memo,
            nodes,
            next_binder,
        )?),
        IntegerNode::Binary(operator, left, right) => {
            use crate::kernel::KernelIntegerOperator as Op;
            let operator = match operator {
                Op::Add => IntegerTermBinaryOp::Add,
                Op::Subtract => IntegerTermBinaryOp::Subtract,
                Op::Multiply => IntegerTermBinaryOp::Multiply,
                Op::TruncatingQuotient => IntegerTermBinaryOp::TruncatingQuotient,
                Op::TruncatingRemainder => IntegerTermBinaryOp::TruncatingRemainder,
                Op::Negate => unreachable!("negation is a unary Integer node"),
            };
            AlphaIntegerNode::Binary {
                operator,
                left: alpha_integer_node(&left, bindings, memo, nodes, next_binder)?,
                right: alpha_integer_node(&right, bindings, memo, nodes, next_binder)?,
            }
        }
        IntegerNode::Application(application) => AlphaIntegerNode::PureFunctionApplication {
            name: application.name().to_owned(),
            arguments: application
                .arguments()
                .iter()
                .map(|argument| {
                    alpha_pure_function_argument_key_with_bindings::<false>(
                        argument,
                        bindings,
                        next_binder,
                    )
                })
                .collect::<Option<Vec<_>>>()?,
        },
        IntegerNode::Match(matched) => {
            let (scrutinee, arms) = matched.integer_parts().ok()?;
            AlphaIntegerNode::AlgebraicMatch {
                scrutinee: Box::new(alpha_algebraic_key_with_bindings::<false>(
                    &scrutinee,
                    bindings,
                    next_binder,
                )?),
                arms: match_keys::scoped_arms(
                    arms.iter()
                        .map(|arm| (arm.variant.as_str(), arm.bindings.as_slice(), &arm.body)),
                    match_keys::written_declaration,
                    |body, bindings, next_binder| {
                        alpha_integer_node(body, bindings, memo, nodes, next_binder)
                    },
                    bindings,
                    next_binder,
                )?,
            }
        }
        IntegerNode::If {
            guard,
            then_term,
            else_term,
        } => AlphaIntegerNode::If {
            condition: Box::new(alpha_condition_view_key::<false>(
                crate::kernel::BooleanOperandView::Shared(guard),
                bindings,
                next_binder,
            )?),
            then_term: alpha_integer_node(&then_term, bindings, memo, nodes, next_binder)?,
            else_term: alpha_integer_node(&else_term, bindings, memo, nodes, next_binder)?,
        },
        IntegerNode::Fold(fold) => {
            let IntegerFoldNode {
                index,
                initial,
                accumulator,
                item,
                body,
            } = fold.integer_parts().ok()?;
            let alpha_index = match &index {
                crate::kernel::IntegerRangeFoldIndex::Int32 { start, end }
                | crate::kernel::IntegerRangeFoldIndex::UInt64 { start, end } => {
                    let start = alpha_machine_key::<false>(
                        start.machine_operand().operand_view(),
                        bindings,
                        next_binder,
                    )?;
                    let end = alpha_machine_key::<false>(
                        end.machine_operand().operand_view(),
                        bindings,
                        next_binder,
                    )?;
                    // The kinds order their endpoints differently, so equal
                    // endpoint terms do not make equal folds.
                    if matches!(index, crate::kernel::IntegerRangeFoldIndex::Int32 { .. }) {
                        AlphaIntegerRangeIndex::Int32(start, end)
                    } else {
                        AlphaIntegerRangeIndex::UInt64(start, end)
                    }
                }
                crate::kernel::IntegerRangeFoldIndex::Integer { start, end } => {
                    AlphaIntegerRangeIndex::Integer(
                        alpha_integer_node(start, bindings, memo, nodes, next_binder)?,
                        alpha_integer_node(end, bindings, memo, nodes, next_binder)?,
                    )
                }
            };
            let initial = alpha_integer_node(&initial, bindings, memo, nodes, next_binder)?;
            alpha_integer_fold_node(
                alpha_index,
                initial,
                accumulator,
                item,
                bindings,
                next_binder,
                |bindings, next_binder| {
                    alpha_integer_node(&body, bindings, memo, nodes, next_binder)
                },
            )?
        }
    };
    let index = nodes.len();
    nodes.push(node);
    memo.insert(cache_key, index);
    Some(index)
}

/// Finish a fold key from endpoints and an initial value resolved in outer scope.
fn alpha_integer_fold_node(
    index: AlphaIntegerRangeIndex,
    initial: usize,
    accumulator: Variable,
    item: Variable,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
    body: impl FnOnce(&mut AlphaBindings, &mut usize) -> Option<usize>,
) -> Option<AlphaIntegerNode> {
    let accumulator_index = *next_binder;
    *next_binder = (*next_binder).checked_add(1)?;
    let item_index = *next_binder;
    *next_binder = (*next_binder).checked_add(1)?;
    let item_is_integer = matches!(&index, AlphaIntegerRangeIndex::Integer(..));
    let parent_integer_scope = bindings.integer_scope;
    let parent_bitvector_scope = bindings.bitvector_scope;
    let integer_scope = bindings.next_scope_id;
    let mut next_scope_id = integer_scope.checked_add(1)?;
    let bitvector_scope = if item_is_integer {
        parent_bitvector_scope
    } else {
        let scope = next_scope_id;
        next_scope_id = next_scope_id.checked_add(1)?;
        scope
    };
    let old_accumulator = bindings.integer.insert(accumulator, accumulator_index);
    let old_item = if item_is_integer {
        bindings.integer.insert(item, item_index)
    } else {
        bindings.bitvector.insert(item, item_index)
    };
    bindings.next_scope_id = next_scope_id;
    bindings.integer_scope = integer_scope;
    bindings.bitvector_scope = bitvector_scope;
    let body_index = body(bindings, next_binder);
    bindings.integer_scope = parent_integer_scope;
    bindings.bitvector_scope = parent_bitvector_scope;
    // Restore in reverse insertion order, including an outer binding
    // shadowed by this body. Endpoints and initial stay in outer scope.
    if let Some(previous) = old_item {
        if item_is_integer {
            bindings.integer.insert(item, previous);
        } else {
            bindings.bitvector.insert(item, previous);
        }
    } else if item_is_integer {
        bindings.integer.remove(&item);
    } else {
        bindings.bitvector.remove(&item);
    }
    if let Some(previous) = old_accumulator {
        bindings.integer.insert(accumulator, previous);
    } else {
        bindings.integer.remove(&accumulator);
    }
    let body_index = body_index?;
    Some(AlphaIntegerNode::RangeFold {
        index,
        initial,
        accumulator: accumulator_index,
        item: item_index,
        body: body_index,
    })
}

fn alpha_variable_key<const ALLOW_LOADS: bool>(
    variable: Variable,
    bindings: &BTreeMap<Variable, usize>,
) -> Option<AlphaVariableKey> {
    if !ALLOW_LOADS && crate::kernel::is_load_variable(&variable) {
        return None;
    }
    Some(
        bindings
            .get(&variable)
            .copied()
            .map(AlphaVariableKey::Bound)
            .unwrap_or(AlphaVariableKey::Free(variable)),
    )
}

fn alpha_variable_key_with_bindings<const ALLOW_LOADS: bool>(
    variable: Variable,
    bindings: &AlphaBindings,
    carrier_bindings: &BTreeMap<Variable, usize>,
) -> Option<AlphaVariableKey> {
    if let Some(ordinal) = carrier_bindings.get(&variable) {
        return Some(AlphaVariableKey::Bound(*ordinal));
    }
    if bindings.state_aware && crate::kernel::is_load_variable(&variable) {
        // An unbound registered load is represented by its state-bearing
        // load node at bitvector/pointer-offset positions.  Address bases
        // and logical variables have no load form, so reject them here and
        // let the ordinary checked path decide the fact.
        return None;
    }
    alpha_variable_key::<ALLOW_LOADS>(variable, carrier_bindings)
}

fn alpha_registered_load_pointer_with_bindings<const ALLOW_LOADS: bool>(
    variable: Variable,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaRegisteredLoadId> {
    let cache_key = (
        variable,
        bindings.integer_scope,
        bindings.bitvector_scope,
        *next_binder,
    );
    if let Some((load_id, next_after)) = bindings.registered_load_memo.get(&cache_key) {
        *next_binder = *next_after;
        return Some(load_id.clone());
    }
    if !bindings.registered_load_stack.insert(variable) {
        return None;
    }
    let result = (|| {
        let (point, pointer) = crate::kernel::registered_load_point_for_variable(&variable)?;
        let kind = crate::kernel::registered_load_kind_for_variable(&variable)?;
        let retained_state = alpha_read_state_key(&point, bindings)?;
        let pointer =
            alpha_pointer_key_with_bindings::<ALLOW_LOADS>(&pointer, bindings, next_binder)?;
        let interner = match bindings.load_interner.clone() {
            Some(interner) => interner,
            None => {
                let interner = alpha_registered_load_interner()?;
                bindings.load_interner = Some(interner.clone());
                interner
            }
        };
        alpha_work_checkpoint(bindings, 1)?;
        let load_id = intern_alpha_registered_load(
            &interner,
            retained_state,
            pointer,
            AlphaLoadDecoding::Read(kind),
        )?;
        Some((load_id, *next_binder))
    })();
    bindings.registered_load_stack.remove(&variable);
    let (load_id, next_after) = result?;
    bindings
        .registered_load_memo
        .insert(cache_key, (load_id.clone(), next_after));
    Some(load_id)
}

/// A pointer read keyed by the exact state and the alpha key of the
/// address it reads, as `alpha_registered_load_pointer_with_bindings` keys a
/// load variable: a binder inside the address renames, and two reads match
/// only when they read one state at alpha-equal addresses.
fn alpha_pointer_load_with_bindings<const ALLOW_LOADS: bool>(
    load: &crate::kernel::Load,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaRegisteredLoadId> {
    let cache_key = (
        load.clone(),
        bindings.integer_scope,
        bindings.bitvector_scope,
        *next_binder,
    );
    if let Some((load_id, next_after)) = bindings.pointer_load_memo.get(&cache_key) {
        *next_binder = *next_after;
        return Some(load_id.clone());
    }
    if !bindings.pointer_load_stack.insert(load.clone()) {
        return None;
    }
    let result = (|| {
        let point = load.point();
        let mut retained_state = alpha_point_key(point, bindings)?;
        // Keyed like the load itself: its read key and cell, never a
        // decoding category, pointee type or selection kind.
        retained_state.key = AlphaStateIdentity::Read(point.read_key());
        let address =
            alpha_pointer_key_with_bindings::<ALLOW_LOADS>(load.cell(), bindings, next_binder)?;
        let interner = match bindings.load_interner.clone() {
            Some(interner) => interner,
            None => {
                let interner = alpha_registered_load_interner()?;
                bindings.load_interner = Some(interner.clone());
                interner
            }
        };
        alpha_work_checkpoint(bindings, 1)?;
        let load_id = intern_alpha_registered_load(
            &interner,
            retained_state,
            address,
            AlphaLoadDecoding::Pointer,
        )?;
        Some((load_id, *next_binder))
    })();
    bindings.pointer_load_stack.remove(load);
    let (load_id, next_after) = result?;
    bindings
        .pointer_load_memo
        .insert(cache_key, (load_id.clone(), next_after));
    Some(load_id)
}

fn alpha_pointer_offset_key_with_bindings<const ALLOW_LOADS: bool>(
    offset: &AddressOffset,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaAddressOffsetKey> {
    alpha_work_checkpoint(bindings, 1)?;
    Some(Canonical::new(match offset.view() {
        OffsetView::Constant(value) => AlphaPointerOffsetNode::Constant(value),
        OffsetView::Variable(variable)
            if bindings.state_aware
                && crate::kernel::is_load_variable(&variable)
                && !bindings.bitvector.contains_key(&variable) =>
        {
            let load_id = alpha_registered_load_pointer_with_bindings::<ALLOW_LOADS>(
                variable,
                bindings,
                next_binder,
            )?;
            AlphaPointerOffsetNode::RegisteredLoad(load_id)
        }
        OffsetView::Variable(variable) => {
            AlphaPointerOffsetNode::Variable(alpha_variable_key_with_bindings::<ALLOW_LOADS>(
                variable,
                bindings,
                &bindings.bitvector,
            )?)
        }
        OffsetView::Add(left, right) => AlphaPointerOffsetNode::Add(
            alpha_pointer_offset_key_with_bindings::<ALLOW_LOADS>(left, bindings, next_binder)?,
            alpha_pointer_offset_key_with_bindings::<ALLOW_LOADS>(right, bindings, next_binder)?,
        ),
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } => AlphaPointerOffsetNode::Int32Scaled {
            value: Canonical::new(alpha_machine_key::<ALLOW_LOADS>(
                value.operand_view(),
                bindings,
                next_binder,
            )?),
            byte_width,
        },
        OffsetView::Int64Scaled {
            index: value,
            byte_width,
            unsigned,
        } => AlphaPointerOffsetNode::Int64Scaled {
            value: Canonical::new(alpha_machine_key::<ALLOW_LOADS>(
                value.operand_view(),
                bindings,
                next_binder,
            )?),
            byte_width,
            unsigned,
        },
    }))
}

fn alpha_address_base_key<const ALLOW_LOADS: bool>(
    block: &AddressBase,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaAddressBaseKey> {
    Some(match block {
        AddressBase::ReferenceCarrier { referent, instance } => {
            AlphaAddressBaseKey::ReferenceCarrier(referent.clone(), instance.clone())
        }
        AddressBase::AggregateReturn { frame } => AlphaAddressBaseKey::AggregateReturn(*frame),
        AddressBase::ContractResult => AlphaAddressBaseKey::ContractResult,
        AddressBase::ContractException => AlphaAddressBaseKey::ContractException,
        // Keyed as the scalar and algebraic applications are, argument by
        // argument: a quantified fact is found only by its key, so a block
        // with none would hide every universal over a pointer result.
        AddressBase::PureFunctionApplication(application) => {
            AlphaAddressBaseKey::PureFunctionApplication {
                name: application.name().to_string(),
                arguments: application
                    .arguments()
                    .iter()
                    .map(|argument| {
                        alpha_pure_function_argument_key_with_bindings::<ALLOW_LOADS>(
                            argument,
                            bindings,
                            next_binder,
                        )
                    })
                    .collect::<Option<Vec<_>>>()?,
            }
        }
        AddressBase::StaticObject { binding } => AlphaAddressBaseKey::StaticObject(binding.clone()),
        AddressBase::AutomaticLocal { binding, instance } => {
            AlphaAddressBaseKey::AutomaticLocal(binding.clone(), instance.clone())
        }
        AddressBase::Concrete(name) => AlphaAddressBaseKey::Concrete(name.clone()),
        AddressBase::StringLiteral { identity, bytes } => AlphaAddressBaseKey::StringLiteral {
            identity: identity.clone(),
            bytes: bytes.clone(),
        },
        AddressBase::Function(name) => AlphaAddressBaseKey::Function(name.clone()),
        AddressBase::FunctionSymbolic(variable) => {
            AlphaAddressBaseKey::FunctionSymbolic(alpha_variable_key_with_bindings::<ALLOW_LOADS>(
                *variable,
                bindings,
                &bindings.bitvector,
            )?)
        }
        AddressBase::ExternalArgument => AlphaAddressBaseKey::ExternalArgument,
        AddressBase::ExternalObject(variable) => {
            AlphaAddressBaseKey::ExternalObject(alpha_variable_key_with_bindings::<ALLOW_LOADS>(
                *variable,
                bindings,
                &bindings.bitvector,
            )?)
        }
        AddressBase::Symbolic(variable)
            if bindings.state_aware
                && crate::kernel::is_load_variable(variable)
                && !bindings.bitvector.contains_key(variable) =>
        {
            AlphaAddressBaseKey::RegisteredLoad(alpha_registered_load_pointer_with_bindings::<
                ALLOW_LOADS,
            >(*variable, bindings, next_binder)?)
        }
        AddressBase::Symbolic(variable) => {
            AlphaAddressBaseKey::Symbolic(alpha_variable_key_with_bindings::<ALLOW_LOADS>(
                *variable,
                bindings,
                &bindings.bitvector,
            )?)
        }
        AddressBase::Load(load) if bindings.state_aware => AlphaAddressBaseKey::LoadedRead(
            alpha_pointer_load_with_bindings::<ALLOW_LOADS>(load, bindings, next_binder)?,
        ),
        AddressBase::Load(load) => AlphaAddressBaseKey::Load(load.clone()),
        AddressBase::SliceData(load) => AlphaAddressBaseKey::SliceData(load.clone()),
        AddressBase::Heap(identity) => AlphaAddressBaseKey::Heap(*identity),
        AddressBase::Temporary(identity) => AlphaAddressBaseKey::Temporary(*identity),
    })
}

fn alpha_pointer_key_with_bindings<const ALLOW_LOADS: bool>(
    pointer: &Address,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaAddressKey> {
    alpha_work_checkpoint(bindings, 1)?;
    let block = alpha_address_base_key::<ALLOW_LOADS>(&pointer.base, bindings, next_binder)?;
    Some(AlphaAddressKey {
        base: block,
        offset: alpha_pointer_offset_key_with_bindings::<ALLOW_LOADS>(
            &pointer.offset,
            bindings,
            next_binder,
        )?,
    })
}

fn program_scalar(
    value: &ProgramValue,
) -> Option<(ProgramType, crate::kernel::MachineOperandView<'_>)> {
    use crate::kernel::MachineOperandView::Shared;
    Some(match value.numeric_value() {
        ProgramValue::Bool(term) => (ProgramType::Bool, term.operand_view()),
        ProgramValue::Float32(term) => (ProgramType::Float32, Shared(term.root())),
        ProgramValue::Float64(term) => (ProgramType::Float64, Shared(term.root())),
        integer => {
            let (format, operand) = integer.written_integer_operand()?;
            (format.program_type(), operand)
        }
    })
}

fn retained_scalar(
    mut producer: &crate::kernel::RetainedProgramValue,
) -> Option<(ProgramType, crate::kernel::MachineOperandView<'_>)> {
    // Like a native program value, a pointer-sized integer contributes its
    // numeric projection. Follow the producer without writing the pointer
    // or reconstructing a call argument around the selected operand.
    loop {
        if let Some((numeric, _)) = producer.written_pointer_integer_parts() {
            producer = numeric;
        } else if let Some(slot) = producer.root().and_then(KernelTerm::written_scalar_slot) {
            producer = slot;
        } else {
            break;
        }
    }
    if let Some(value) = producer.stored_native_value() {
        return program_scalar(value);
    }
    if let Some((format, operand)) = producer.value().written_machine() {
        return Some((format.program_type(), operand));
    }
    let crate::kernel::FloatOperandView::Shared(root) = producer.value().float()? else {
        unreachable!("retained floating producer")
    };
    Some((
        producer.program_type(),
        crate::kernel::MachineOperandView::Shared(root),
    ))
}

fn alpha_retained_program_value_key<const ALLOW_LOADS: bool>(
    producer: &crate::kernel::RetainedProgramValue,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaProgramValueKey> {
    if let Some((ty, operand)) = retained_scalar(producer) {
        alpha_work_checkpoint(bindings, 1)?;
        return Some(AlphaProgramValueKey::Scalar(
            ty,
            alpha_machine_key::<ALLOW_LOADS>(operand, bindings, next_binder)?,
        ));
    }
    alpha_program_value_key_with_bindings::<ALLOW_LOADS>(producer.old_form(), bindings, next_binder)
}

fn alpha_program_value_key_with_bindings<const ALLOW_LOADS: bool>(
    value: &ProgramValue,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaProgramValueKey> {
    alpha_work_checkpoint(bindings, 1)?;
    Some(match value {
        ProgramValue::Void => AlphaProgramValueKey::Void,
        ProgramValue::Parameter(term) => {
            AlphaProgramValueKey::Parameter(Box::new(alpha_algebraic_key_with_bindings::<
                ALLOW_LOADS,
            >(term, bindings, next_binder)?))
        }
        ProgramValue::Pointer(pointer) => AlphaProgramValueKey::Pointer {
            pointer: alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
                pointer.address(),
                bindings,
                next_binder,
            )?,
            provenance: alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
                pointer.provenance(),
                bindings,
                next_binder,
            )?,
            bounds_known: pointer.bounds_are_known(),
            bounds_owner: if pointer.bounds_are_known() {
                None
            } else {
                match pointer.bounds_owner() {
                    Some(origin) => Some(alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
                        origin,
                        bindings,
                        next_binder,
                    )?),
                    None => None,
                }
            },
            bounds: match pointer.bounds() {
                Some(bounds) => Some((
                    alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
                        bounds.start(),
                        bindings,
                        next_binder,
                    )?,
                    alpha_machine_key::<ALLOW_LOADS>(
                        crate::kernel::MachineOperandView::Shared(bounds.width()),
                        bindings,
                        next_binder,
                    )?,
                )),
                None => None,
            },
            count: crate::kernel::PointerMetadataKey(
                match pointer
                    .shared()
                    .element_count_root()
                    .map(crate::kernel::MachineOperandView::Shared)
                {
                    Some(count) => Some(alpha_machine_key::<ALLOW_LOADS>(
                        count,
                        bindings,
                        next_binder,
                    )?),
                    None => None,
                },
            ),
        },
        other => {
            let (ty, term) = program_scalar(other)?;
            AlphaProgramValueKey::Scalar(
                ty,
                alpha_machine_key::<ALLOW_LOADS>(term, bindings, next_binder)?,
            )
        }
    })
}

fn alpha_algebraic_key_with_bindings<const ALLOW_LOADS: bool>(
    term: &AlgebraicTerm,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaAlgebraicKey> {
    alpha_work_checkpoint(bindings, 1)?;
    Some(match &term.node {
        AlgebraicTermNode::Variable(variable) => AlphaAlgebraicKey::Variable(
            term.algebraic_type.clone(),
            bindings
                .algebraic
                .get(variable)
                .copied()
                .map_or(AlphaVariableKey::Free(*variable), AlphaVariableKey::Bound),
        ),
        AlgebraicTermNode::Constructor { variant, fields } => AlphaAlgebraicKey::Constructor {
            algebraic_type: term.algebraic_type.clone(),
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|field| {
                    Some(match field {
                        AlgebraicValue::Program(value) => AlphaAlgebraicValueKey::Program(
                            alpha_program_value_key_with_bindings::<ALLOW_LOADS>(
                                value,
                                bindings,
                                next_binder,
                            )?,
                        ),
                        AlgebraicValue::Integer(value) => AlphaAlgebraicValueKey::Integer(
                            alpha_integer_key_with_bindings(value, bindings, next_binder)?,
                        ),
                        AlgebraicValue::Algebraic(value) => {
                            AlphaAlgebraicValueKey::Algebraic(alpha_algebraic_key_with_bindings::<
                                ALLOW_LOADS,
                            >(
                                value, bindings, next_binder
                            )?)
                        }
                    })
                })
                .collect::<Option<Vec<_>>>()?,
        },
        AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
            AlphaAlgebraicKey::PureFunctionApplication {
                algebraic_type: term.algebraic_type.clone(),
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        alpha_pure_function_argument_key_with_bindings::<ALLOW_LOADS>(
                            argument,
                            bindings,
                            next_binder,
                        )
                    })
                    .collect::<Option<Vec<_>>>()?,
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => AlphaAlgebraicKey::MemoryLoad {
            algebraic_type: term.algebraic_type.clone(),
            carrier: {
                alpha_work_checkpoint(bindings, 1)?;
                let read =
                    AlgebraicTermNode::written_memory_read(memory, pointer, &term.algebraic_type);
                let (point, address, kind) = read.written_read_parts();
                alpha_machine_read_key::<ALLOW_LOADS>(point, address, kind, bindings, next_binder)?
            },
        },
        AlgebraicTermNode::Match { scrutinee, arms } => {
            let (scrutinee, arms) =
                match_keys::algebraic::<ALLOW_LOADS>(scrutinee, arms, bindings, next_binder)?;
            AlphaAlgebraicKey::Match {
                algebraic_type: term.algebraic_type.clone(),
                scrutinee: Box::new(scrutinee),
                arms,
            }
        }
        AlgebraicTermNode::If { .. } => {
            return None;
        }
    })
}

fn alpha_pure_function_argument_key_with_bindings<const ALLOW_LOADS: bool>(
    argument: &PureFunctionArgument,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaPureFunctionArgumentKey> {
    alpha_work_checkpoint(bindings, 1)?;
    Some(match argument {
        PureFunctionArgument::SharedMachine(value) => {
            AlphaPureFunctionArgumentKey::Value(AlphaProgramValueKey::Scalar(
                value.ty().program_type(),
                alpha_machine_key::<ALLOW_LOADS>(value.operand_view(), bindings, next_binder)?,
            ))
        }
        PureFunctionArgument::Value(value) => AlphaPureFunctionArgumentKey::Value(
            alpha_program_value_key_with_bindings::<ALLOW_LOADS>(value, bindings, next_binder)?,
        ),
        PureFunctionArgument::Integer(value) => AlphaPureFunctionArgumentKey::Integer(
            alpha_integer_key_with_bindings(value, bindings, next_binder)?,
        ),
        PureFunctionArgument::Algebraic(value) => AlphaPureFunctionArgumentKey::Algebraic(
            alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(value, bindings, next_binder)?,
        ),
        PureFunctionArgument::ArrayRef {
            point,
            pointer,
            element_type,
        } => AlphaPureFunctionArgumentKey::ArrayRef {
            memory: match point {
                Some(point) => Some(alpha_point_key(point, bindings)?),
                None => None,
            },
            pointer: alpha_program_value_key_with_bindings::<ALLOW_LOADS>(
                pointer,
                bindings,
                next_binder,
            )?,
            element_type: *element_type,
        },
    })
}

fn alpha_application_count_key<const ALLOW_LOADS: bool>(
    application: &crate::kernel::SharedPureApplication,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaBitvectorKey> {
    Some(AlphaBitvectorKey::PureApplicationCount {
        name: application.name().to_owned(),
        arguments: alpha_application_arguments::<ALLOW_LOADS>(application, bindings, next_binder)?,
    })
}

fn alpha_application_slot_key<const ALLOW_LOADS: bool>(
    argument: crate::kernel::ApplicationArgumentView<'_>,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaPureFunctionArgumentKey> {
    use crate::kernel::ApplicationArgumentView;
    match argument {
        ApplicationArgumentView::Descriptor(argument) => {
            alpha_pure_function_argument_key_with_bindings::<ALLOW_LOADS>(
                argument,
                bindings,
                next_binder,
            )
        }
        ApplicationArgumentView::Scalar(producer) => {
            alpha_work_checkpoint(bindings, 1)?;
            Some(AlphaPureFunctionArgumentKey::Value(
                alpha_retained_program_value_key::<ALLOW_LOADS>(producer, bindings, next_binder)?,
            ))
        }
    }
}

fn alpha_application_arguments<const ALLOW_LOADS: bool>(
    application: &crate::kernel::SharedPureApplication,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<Vec<AlphaPureFunctionArgumentKey>> {
    (0..application.arity())
        .map(|index| {
            alpha_application_slot_key::<ALLOW_LOADS>(
                application.argument_slot(index)?,
                bindings,
                next_binder,
            )
        })
        .collect()
}

fn alpha_written_word_slot_key<const ALLOW_LOADS: bool>(
    slot: &crate::kernel::WrittenWordSlot,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaBitvectorKey> {
    use crate::kernel::WrittenWordSlot;
    match slot {
        WrittenWordSlot::Read(read, _) => {
            alpha_work_checkpoint(bindings, 1)?;
            let (point, address, kind) = read.written_read_parts();
            alpha_machine_read_key::<ALLOW_LOADS>(point, address, kind, bindings, next_binder)
        }
        WrittenWordSlot::Address(address, _, _) => {
            alpha_work_checkpoint(bindings, 1)?;
            Some(AlphaBitvectorKey::Address(Box::new(
                alpha_pointer_key_with_bindings::<ALLOW_LOADS>(address, bindings, next_binder)?,
            )))
        }
        WrittenWordSlot::BoolCast(to, guard, _) => {
            alpha_work_checkpoint(bindings, 1)?;
            Some(AlphaBitvectorKey::BoolCast(
                *to,
                Box::new(alpha_condition_view_key::<ALLOW_LOADS>(
                    guard.producer_view(),
                    bindings,
                    next_binder,
                )?),
            ))
        }
        WrittenWordSlot::IntegerConversion(value, destination, _) => {
            alpha_work_checkpoint(bindings, 1)?;
            Some(AlphaBitvectorKey::IntegerToMachine(
                *destination,
                alpha_shared_integer_key_with_bindings(value, bindings, next_binder)?,
            ))
        }
        WrittenWordSlot::MixedCall(_)
        | WrittenWordSlot::Float(_)
        | WrittenWordSlot::Call(_)
        | WrittenWordSlot::Produced(_)
        | WrittenWordSlot::Compound(_)
        | WrittenWordSlot::Leaf(..) => {
            unreachable!("call edges and arithmetic producers are indexed as machine nodes")
        }
    }
}

fn alpha_machine_read_key<const ALLOW_LOADS: bool>(
    point: &crate::kernel::ProgramPoint,
    address: &Address,
    kind: LoadKind,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaBitvectorKey> {
    if !ALLOW_LOADS && !bindings.state_aware {
        return None;
    }
    bindings.raw_state_load_seen = true;
    if bindings.state_aware {
        let retained_state = alpha_read_state_key(point, bindings)?;
        let pointer =
            alpha_pointer_key_with_bindings::<ALLOW_LOADS>(address, bindings, next_binder)?;
        let interner = match bindings.load_interner.clone() {
            Some(interner) => interner,
            None => {
                let interner = alpha_registered_load_interner()?;
                bindings.load_interner = Some(interner.clone());
                interner
            }
        };
        alpha_work_checkpoint(bindings, 1)?;
        return Some(AlphaBitvectorKey::RegisteredLoad(
            intern_alpha_registered_load(
                &interner,
                retained_state,
                pointer,
                AlphaLoadDecoding::Read(kind),
            )?,
        ));
    }
    let pointer = Box::new(alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
        address,
        bindings,
        next_binder,
    )?);
    if point.read_version_id().is_some() {
        let mut state = AlphaStateKey::new(&point.seen_memory());
        state.key = AlphaStateIdentity::Read(point.read_key());
        Some(AlphaBitvectorKey::IndexedLoad(state, pointer, kind))
    } else {
        Some(AlphaBitvectorKey::Load(pointer, kind))
    }
}

fn alpha_machine_scalar_key<const ALLOW_LOADS: bool>(
    view: crate::kernel::MachineOperandView<'_>,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaBitvectorKey> {
    if let Some(variable) = view.variable() {
        // A load variable hides state, even when it occurs under a binder.
        if !ALLOW_LOADS && !bindings.state_aware && crate::kernel::is_load_variable(variable) {
            return None;
        }
        return Some(if let Some(ordinal) = bindings.bitvector.get(variable) {
            AlphaBitvectorKey::Variable(AlphaVariableKey::Bound(*ordinal))
        } else {
            match crate::kernel::is_load_variable(variable)
                .then(|| crate::kernel::registered_load_for_variable(variable))
                .flatten()
            {
                Some(_) if bindings.state_aware => {
                    let load_id = alpha_registered_load_pointer_with_bindings::<ALLOW_LOADS>(
                        *variable,
                        bindings,
                        next_binder,
                    )?;
                    AlphaBitvectorKey::RegisteredLoad(load_id)
                }
                Some((_, pointer)) => AlphaBitvectorKey::Load(
                    Box::new(alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
                        &pointer,
                        bindings,
                        next_binder,
                    )?),
                    crate::kernel::registered_load_kind_for_variable(variable)?,
                ),
                None => {
                    AlphaBitvectorKey::Variable(alpha_variable_key_with_bindings::<ALLOW_LOADS>(
                        *variable,
                        bindings,
                        &bindings.bitvector,
                    )?)
                }
            }
        });
    }
    alpha_machine_literal_key(view.direct_literal()?)
}

fn alpha_machine_literal_key(
    literal: &crate::kernel::KernelMachineLiteral,
) -> Option<AlphaBitvectorKey> {
    let (format, bits) = literal.written_bits();
    Some(match format {
        // A uint32 constant is its word's Constant (rule K1).
        MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
            AlphaBitvectorKey::Constant(constant_u32(bits))
        }
        MachineIntegerType::Int64 => AlphaBitvectorKey::Int64Constant(constant_i64(bits)),
        MachineIntegerType::UInt64 => AlphaBitvectorKey::UInt64Constant(constant_u64(bits)),
        _ => AlphaBitvectorKey::MachineIntegerConstant(literal.constant_at(format)?),
    })
}

// Alpha identity preserves the written relation and truth. In particular,
// `obtain` must not silently mirror a named existential's body.
fn alpha_machine_relation(relation: crate::kernel::CompareRelation) -> u8 {
    match relation {
        crate::kernel::CompareRelation::Equal => 0,
        crate::kernel::CompareRelation::LessThan => 2,
        crate::kernel::CompareRelation::LessEqual => 3,
        crate::kernel::CompareRelation::GreaterThan => 4,
        crate::kernel::CompareRelation::GreaterEqual => 5,
    }
}

fn alpha_written_comparison_key<const ALLOW_LOADS: bool>(
    view: crate::kernel::machine_integer::comparison::NativeComparisonView<'_>,
    relation: u8,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaConditionKey> {
    let mut view = view.widened().unwrap_or(view);
    if relation >= 4 {
        view.operands.swap(0, 1);
    }
    alpha_comparison_key::<ALLOW_LOADS>(
        view.format,
        relation,
        view.operands
            .each_ref()
            .map(|operand| operand.operand_view()),
        bindings,
        next_binder,
    )
}

fn alpha_comparison_key<const ALLOW_LOADS: bool>(
    format: MachineIntegerType,
    relation: u8,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaConditionKey> {
    alpha_work_checkpoint(bindings, 1)?;
    let format = if relation <= 1 {
        match format {
            MachineIntegerType::UInt8 => MachineIntegerType::Int8,
            MachineIntegerType::UInt16 => MachineIntegerType::Int16,
            MachineIntegerType::UInt32 => MachineIntegerType::Int32,
            MachineIntegerType::UInt64 => MachineIntegerType::Int64,
            other => other,
        }
    } else {
        format
    };
    Some(AlphaConditionKey::MachineComparison(
        format,
        relation,
        alpha_machine_key::<ALLOW_LOADS>(operands[0], bindings, next_binder)?,
        alpha_machine_key::<ALLOW_LOADS>(operands[1], bindings, next_binder)?,
    ))
}

fn alpha_boolean_application_key<const ALLOW_LOADS: bool>(
    application: &crate::kernel::SharedPureApplication,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaConditionKey> {
    Some(AlphaConditionKey::BoolApplication {
        name: application.name().to_owned(),
        arguments: alpha_application_arguments::<ALLOW_LOADS>(application, bindings, next_binder)?,
    })
}

/// A narrow comparison's key, read from its operand views: a typed root is
/// observed at the comparison's format and a literal keeps its value, so the
/// widened comparison keys as the written one without exporting its words.
fn alpha_narrow_comparison_key<const ALLOW_LOADS: bool>(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaConditionKey> {
    use crate::kernel::MachineOperandView as V;
    use crate::kernel::machine_integer::comparison::{ComparisonOperand, machine_comparison_view};
    fn operand(format: MachineIntegerType, view: V<'_>) -> Option<ComparisonOperand<'_>> {
        if let Some(literal) = view.written_literal() {
            let integer = literal.constant_at(format)?.to_integer();
            return ComparisonOperand::literal_at(format, &integer);
        }
        Some(match view {
            V::Old(word) => ComparisonOperand::Written(word),
            V::Shared(root) => ComparisonOperand::Observation(
                crate::kernel::SharedMachineIntegerTerm::from_shared(format, root.clone())?,
            ),
        })
    }
    let [left, right] = operands;
    let view = machine_comparison_view(
        format,
        relation,
        [operand(format, left)?, operand(format, right)?],
        true,
    );
    alpha_written_comparison_key::<ALLOW_LOADS>(
        view,
        alpha_machine_relation(relation),
        bindings,
        next_binder,
    )
}

fn alpha_condition_view_key<const ALLOW_LOADS: bool>(
    operand: crate::kernel::BooleanOperandView<'_>,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaConditionKey> {
    if let Some(value) = operand.constant() {
        alpha_work_checkpoint(bindings, 1)?;
        return Some(AlphaConditionKey::Constant(value));
    }
    if let Some([guard, yes, no]) = operand.conditional() {
        alpha_work_checkpoint(bindings, 1)?;
        return Some(AlphaConditionKey::BoolIf(
            Box::new(alpha_condition_view_key::<ALLOW_LOADS>(
                guard,
                bindings,
                next_binder,
            )?),
            Box::new(alpha_condition_view_key::<ALLOW_LOADS>(
                yes,
                bindings,
                next_binder,
            )?),
            Box::new(alpha_condition_view_key::<ALLOW_LOADS>(
                no,
                bindings,
                next_binder,
            )?),
        ));
    }
    if let Some([left, right]) = operand.equality() {
        alpha_work_checkpoint(bindings, 1)?;
        return Some(AlphaConditionKey::BoolEqual(
            Box::new(alpha_condition_view_key::<ALLOW_LOADS>(
                left,
                bindings,
                next_binder,
            )?),
            Box::new(alpha_condition_view_key::<ALLOW_LOADS>(
                right,
                bindings,
                next_binder,
            )?),
        ));
    }
    if let Some(call) = operand.written_call() {
        alpha_work_checkpoint(bindings, 1)?;
        return alpha_boolean_application_key::<ALLOW_LOADS>(&call, bindings, next_binder);
    }
    if let Some(variable) = operand.variable() {
        alpha_work_checkpoint(bindings, 1)?;
        return Some(AlphaConditionKey::Variable(
            alpha_variable_key_with_bindings::<ALLOW_LOADS>(
                *variable,
                bindings,
                &bindings.bitvector,
            )?,
        ));
    }
    use crate::kernel::machine_integer::comparison::{
        structural_comparison_from_integer_operands, written_integer_comparison,
    };
    if let Some((operator, operands)) = written_integer_comparison(operand) {
        if let Some(view) =
            structural_comparison_from_integer_operands(operator, operands.each_ref(), true)
        {
            let relation = match operator {
                IntegerComparisonOperator::Equal => 0,
                IntegerComparisonOperator::NotEqual => 1,
                IntegerComparisonOperator::LessThan => 2,
                IntegerComparisonOperator::LessEqual => 3,
                IntegerComparisonOperator::GreaterThan => 4,
                IntegerComparisonOperator::GreaterEqual => 5,
            };
            return alpha_written_comparison_key::<ALLOW_LOADS>(
                view,
                relation,
                bindings,
                next_binder,
            );
        }
        alpha_work_checkpoint(bindings, 1)?;
        let [left, right] = &operands;
        return Some(AlphaConditionKey::IntegerComparison(
            operator,
            alpha_shared_integer_key_with_bindings(left, bindings, next_binder)?,
            alpha_shared_integer_key_with_bindings(right, bindings, next_binder)?,
        ));
    }
    let crate::kernel::BooleanOperandView::Shared(root) = operand;
    if let Some((operator, roots)) = root.machine_predicate_roots() {
        let operands = roots.map(crate::kernel::MachineOperandView::Shared);
        return match operator {
            BitvectorComparisonOp::Overflows(format, operation) => {
                alpha_work_checkpoint(bindings, 1)?;
                let [left, right] = operands;
                Some(AlphaConditionKey::Overflow(
                    format,
                    operation,
                    alpha_machine_key::<ALLOW_LOADS>(left, bindings, next_binder)?,
                    alpha_machine_key::<ALLOW_LOADS>(right, bindings, next_binder)?,
                ))
            }
            BitvectorComparisonOp::Compare(format, relation) if format.format().bits() < 32 => {
                alpha_narrow_comparison_key::<ALLOW_LOADS>(
                    format,
                    relation,
                    operands,
                    bindings,
                    next_binder,
                )
            }
            BitvectorComparisonOp::Compare(format, relation) => {
                alpha_comparison_key::<ALLOW_LOADS>(
                    format,
                    alpha_machine_relation(relation),
                    operands,
                    bindings,
                    next_binder,
                )
            }
        };
    }
    if let Some([left, right]) = operand.written_algebraic_equality() {
        alpha_work_checkpoint(bindings, 1)?;
        return Some(AlphaConditionKey::AlgebraicEqual(
            Box::new(alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(
                left,
                bindings,
                next_binder,
            )?),
            Box::new(alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(
                right,
                bindings,
                next_binder,
            )?),
        ));
    }
    if operand.float_predicate().is_some() {
        // Quantified matching has no float predicate rule.
        alpha_work_checkpoint(bindings, 1)?;
        return None;
    }
    alpha_work_checkpoint(bindings, 1)?;
    operand.pointer_equality()?.with_written(|pair| {
        Some(match pair {
            crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
                AlphaConditionKey::AddressOffsetEqual(
                    alpha_pointer_offset_key_with_bindings::<ALLOW_LOADS>(
                        left,
                        bindings,
                        next_binder,
                    )?,
                    alpha_pointer_offset_key_with_bindings::<ALLOW_LOADS>(
                        right,
                        bindings,
                        next_binder,
                    )?,
                )
            }
            crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
                AlphaConditionKey::PointerEqual(
                    Box::new(alpha_program_value_key_with_bindings::<ALLOW_LOADS>(
                        &ProgramValue::Pointer(left.clone()),
                        bindings,
                        next_binder,
                    )?),
                    Box::new(alpha_program_value_key_with_bindings::<ALLOW_LOADS>(
                        &ProgramValue::Pointer(right.clone()),
                        bindings,
                        next_binder,
                    )?),
                )
            }
            crate::kernel::WrittenPointerEquality::Address([left, right]) => {
                AlphaConditionKey::AddressEqual(
                    alpha_pointer_key_with_bindings::<ALLOW_LOADS>(left, bindings, next_binder)?,
                    alpha_pointer_key_with_bindings::<ALLOW_LOADS>(right, bindings, next_binder)?,
                )
            }
        })
    })
}

fn alpha_proposition_key<const ALLOW_LOADS: bool>(
    proposition: &Proposition,
    bindings: &mut BTreeMap<Variable, usize>,
    next_binder: &mut usize,
) -> Option<AlphaPropositionKey> {
    let mut environment = AlphaBindings {
        integer: BTreeMap::new(),
        bitvector: bindings.clone(),
        algebraic: bindings.clone(),
        integer_scope: 0,
        bitvector_scope: 0,
        next_scope_id: 1,
        state_aware: false,
        checked_state_binder: None,
        raw_state_load_seen: false,
        registered_load_stack: BTreeSet::new(),
        registered_load_memo: HashMap::new(),
        pointer_load_stack: BTreeSet::new(),
        pointer_load_memo: HashMap::new(),
        load_interner: None,
        work_units: 0,
    };
    alpha_proposition_key_with_bindings::<ALLOW_LOADS>(proposition, &mut environment, next_binder)
}

/// Build the shared identity used for exact stated-requirement lookup and
/// Surface/kernel goal correspondence. MemoryState-aware load keys make a
/// registered load and its spelled load agree only when they name the same
/// memory version.
pub(crate) fn proposition_identity_key(
    proposition: &Proposition,
) -> Option<PropositionIdentityKey> {
    proposition_identity_key_with_raw_load_flag(proposition).map(|(key, _)| key)
}

/// Authority for alpha-renaming a proof-local algebraic binder in a captured
/// array-dependent fact. Array references carry opaque, exact states;
/// raw loads do not, because a quantified C variable can occur inside their
/// state contents. Those cases retain the memory-aware substitution rule.
pub(crate) fn quantified_algebraic_captured_array_identity_key(
    proposition: &Proposition,
) -> Option<PropositionIdentityKey> {
    if !matches!(
        proposition,
        Proposition::ForAll {
            sort: Sort::Algebraic(_),
            ..
        } | Proposition::Exists {
            sort: Sort::Algebraic(_),
            ..
        }
    ) {
        return None;
    }
    proposition_identity_key_with_raw_load_flag(proposition)
        .and_then(|(key, raw_load)| (!raw_load).then_some(key))
}

fn proposition_identity_key_with_raw_load_flag(
    proposition: &Proposition,
) -> Option<(PropositionIdentityKey, bool)> {
    if implication_chain_depth(proposition) > 128 {
        // The identity index is an optimization for exact fact lookup. Keep
        // very deep source-shaped chains in the authoritative fact set
        // without asking the alpha-key builder to recreate their topology.
        return None;
    }
    let mut environment = fold_keys::bindings();
    let key = alpha_proposition_key_with_bindings::<true>(proposition, &mut environment, &mut 0)?;
    Some((PropositionIdentityKey(key), environment.raw_state_load_seen))
}

/// Whether [`proposition_identity_key`] declines `proposition` by shape
/// alone, before any work: a source-shaped implication chain too deep for
/// the alpha-key builder.
pub(crate) fn proposition_identity_key_declines_shape(proposition: &Proposition) -> bool {
    implication_chain_depth(proposition) > 128
}

fn implication_chain_depth(proposition: &Proposition) -> usize {
    let mut depth = 0;
    let mut current = proposition;
    while let Proposition::Implies(_, body) = current {
        depth += 1;
        current = body;
    }
    depth
}

/// Compare propositions up to alpha-renaming of binders, while retaining
/// exact semantic identity for free variables, sorts, connectives, and memory
/// versions. Unsupported proposition forms return `false`.
pub(crate) fn propositions_are_alpha_equal(left: &Proposition, right: &Proposition) -> bool {
    if left == right {
        return true;
    }
    match (
        proposition_identity_key(left),
        proposition_identity_key(right),
    ) {
        (Some(left_key), Some(right_key)) => {
            left_key == right_key && predicate_states_share_storage(left, right)
        }
        // A pair of unsupported propositions must not compare equal merely
        // because both key walks declined to represent them. They are equal
        // when they are the same proposition up to the numbering of their
        // own binders, which one renumbering of each decides exactly.
        (None, None) => {
            proposition_with_canonical_binders(left) == proposition_with_canonical_binders(right)
        }
        _ => false,
    }
}

/// The structural comparison used when the indexed identity declines.
pub(crate) fn proposition_with_canonical_binders(proposition: &Proposition) -> Proposition {
    crate::kernel::quantifiers::canonical_binders(proposition)
}

#[cfg(test)]
mod pointer_load_key_tests {
    use super::*;
    use crate::kernel::{Address, Load, ProgramPoint, SymbolicMemory, Variable};

    /// A state-aware key of `load` built with fresh bindings, so equal keys
    /// come from the interner, not from one walk's memo.
    fn key(load: &Load) -> AlphaRegisteredLoadId {
        let mut bindings = fold_keys::bindings();
        bindings.state_aware = true;
        alpha_pointer_load_with_bindings::<true>(load, &mut bindings, &mut 0)
            .expect("a pointer load has a state-aware key")
    }

    /// A pointer load is keyed by its load, its read key and cell: two loads
    /// of one cell share a key, two cells do not, and the key is not the one
    /// an eight-byte integer read of the cell gets.
    #[test]
    fn pointer_loads_are_keyed_by_their_load_and_not_by_an_integer_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let cell = Address::symbolic(Variable(998_611));
        let other = Address::symbolic(Variable(998_612));
        let first = key(&Load::at(ProgramPoint::at(&memory), &cell));
        let again = key(&Load::at(ProgramPoint::at(&memory), &cell));
        let elsewhere = key(&Load::at(ProgramPoint::at(&memory), &other));
        assert_eq!(first, again);
        assert_ne!(first, elsewhere);

        let mut bindings = fold_keys::bindings();
        bindings.state_aware = true;
        let word =
            crate::kernel::test_terms::read_word(ProgramPoint::at(&memory), cell, LoadKind::Bits64);
        let key = alpha_machine_key::<true>(
            crate::kernel::MachineOperandView::Shared(&word),
            &mut bindings,
            &mut 0,
        )
        .expect("a state-aware integer read has a key");
        let AlphaMachineNode::Leaf(AlphaBitvectorKey::RegisteredLoad(word)) = &key.nodes[key.root]
        else {
            panic!("a state-aware integer read keys as a registered load");
        };
        let word = word.clone();
        assert_ne!(first, word);
    }
}

#[cfg(test)]
mod proposition_identity_tests {
    use super::*;
    use crate::kernel::test_terms::{
        int32_literal, int32_var, read_word, root_condition, scale_int32,
    };
    use crate::kernel::{ProgramValue, SymbolicMemory};

    fn equal(left: KernelTerm, right: KernelTerm) -> Proposition {
        Proposition::condition_is(
            root_condition::written_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&left, &right],
            ),
            true,
        )
    }

    fn forall(var: u64, body: Proposition) -> Proposition {
        crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(var),
            Sort::Bitvector32,
            body,
        )
    }

    fn local_definedness_fact(memory: &SymbolicMemory, variable: u64) -> Proposition {
        forall(
            variable,
            Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: Address::new(
                    "local:defined-array".into(),
                    scale_int32(int32_var(Variable(variable)), 1),
                ),
                value_type: ProgramType::UInt8,
            },
        )
    }

    #[test]
    fn definedness_identity_keeps_object_and_lifetime_boundaries() {
        let _session = crate::kernel::VerificationSession::enter();
        let array = Address::new("local:defined-array".into(), AddressOffset::constant(0));
        let other = Address::new("local:defined-other".into(), AddressOffset::constant(0));
        let before = SymbolicMemory::new()
            .with_uninitialized_block(array.base.clone(), 4)
            .with_uninitialized_block(other.base.clone(), 4)
            .store(array.clone(), crate::kernel::uint8(7u32));
        let key = proposition_identity_key(&local_definedness_fact(&before, 81_001)).unwrap();
        let disjoint = before.clone().store(
            other,
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(9u32.into())),
        );
        assert_eq!(
            Some(key.clone()),
            proposition_identity_key(&local_definedness_fact(&disjoint, 81_002))
        );
        let affected = before
            .clone()
            .store(array.clone(), crate::kernel::uint8(8u32));
        let retired = before.without_local_block(&array.base);
        let resized = before.clone().with_block(array.base.clone(), 8);
        let unknown_write = before.clone().store(
            Address::symbolic(Variable(81_003)),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(1u32.into())),
        );
        for changed in [affected, retired, resized, unknown_write] {
            assert_ne!(
                Some(key.clone()),
                proposition_identity_key(&local_definedness_fact(&changed, 81_001))
            );
        }
        // An independently constructed unwritten object is not the old one.
        let uninitialized = SymbolicMemory::new().with_uninitialized_block(array.base.clone(), 4);
        assert_ne!(
            Some(key),
            proposition_identity_key(&local_definedness_fact(&uninitialized, 81_001))
        );
    }

    /// Pure-function applications are keyed through typed arguments, so a
    /// separately lowered binder keeps its identity without erasing an array
    /// state or accidentally treating a free variable as bound.
    #[test]
    fn pure_function_applications_compare_equal_up_to_binder_numbering() {
        let application = |bound: u64| {
            equal(
                crate::kernel::test_terms::click_call(
                    "count",
                    vec![crate::kernel::PureFunctionArgument::Value(
                        crate::kernel::test_terms::int32_variable_value(bound),
                    )],
                    crate::kernel::DeclaredResultType::int32(),
                ),
                int32_literal(1),
            )
        };
        let left = forall(2_000_000, application(2_000_000));
        let right = forall(3_000_000, application(3_000_000));
        assert!(proposition_identity_key(&left).is_some());
        assert!(propositions_are_alpha_equal(&left, &right));
        let other = forall(3_000_000, application(7));
        assert!(!propositions_are_alpha_equal(&left, &other));
    }

    #[test]
    fn array_dependent_algebraic_existential_keeps_state_and_binding_identity() {
        let ty = crate::kernel::AlgebraicType::parameter("Fuel".into());
        let pointer = Address::new("alpha-array".into(), AddressOffset::constant(0));
        let before = SymbolicMemory::new().with_block("alpha-array", 8);
        let after = before.clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let make = |binder: u64, argument: u64, memory: SymbolicMemory| {
            crate::kernel::quantifiers::test_exists(
                "fuel".into(),
                Variable(binder),
                Sort::Algebraic(ty.clone()),
                equal(
                    crate::kernel::test_terms::click_call(
                        "walk",
                        vec![
                            PureFunctionArgument::ArrayRef {
                                point: Some(crate::kernel::ProgramPoint::of_memory(&memory)),
                                pointer: ProgramValue::pointer(pointer.clone()),
                                element_type: ProgramType::Int32,
                            },
                            PureFunctionArgument::algebraic(AlgebraicTerm {
                                algebraic_type: ty.clone(),
                                node: AlgebraicTermNode::Variable(Variable(argument)),
                            }),
                        ],
                        crate::kernel::DeclaredResultType::int32(),
                    ),
                    int32_literal(0),
                ),
            )
        };
        let original = make(2_000_000, 2_000_000, before.clone());
        assert!(quantified_algebraic_captured_array_identity_key(&original).is_some());
        assert!(propositions_are_alpha_equal(
            &original,
            &make(3_000_000, 3_000_000, before.clone())
        ));
        assert!(!propositions_are_alpha_equal(
            &original,
            &make(3_000_000, 3_000_000, after)
        ));
        assert!(!propositions_are_alpha_equal(
            &original,
            &make(3_000_000, 2_000_000, before)
        ));
        let raw_load = crate::kernel::quantifiers::test_exists(
            "fuel".into(),
            Variable(2_000_000),
            Sort::Algebraic(ty),
            equal(
                read_word(
                    crate::kernel::ProgramPoint::of_memory(
                        &SymbolicMemory::new().with_block("alpha-array", 8),
                    ),
                    Box::new(pointer),
                    crate::kernel::LoadKind::Int32,
                ),
                int32_literal(0),
            ),
        );
        assert!(quantified_algebraic_captured_array_identity_key(&raw_load).is_none());
    }

    #[test]
    fn alpha_identity_is_capture_safe_and_name_blind() {
        let left = forall(
            1,
            crate::kernel::quantifiers::test_exists(
                "left".into(),
                Variable(2),
                Sort::Bitvector32,
                Proposition::And(
                    Box::new(equal(int32_var(Variable(1)), int32_var(Variable(2)))),
                    Box::new(Proposition::Or(
                        Box::new(equal(int32_var(Variable(2)), int32_var(Variable(1_000)))),
                        Box::new(Proposition::Not(Box::new(equal(
                            int32_var(Variable(1)),
                            int32_literal(0),
                        )))),
                    )),
                ),
            ),
        );
        let right = forall(
            11,
            crate::kernel::quantifiers::test_exists(
                "right".into(),
                Variable(12),
                Sort::Bitvector32,
                Proposition::And(
                    Box::new(equal(int32_var(Variable(11)), int32_var(Variable(12)))),
                    Box::new(Proposition::Or(
                        Box::new(equal(int32_var(Variable(12)), int32_var(Variable(1_000)))),
                        Box::new(Proposition::Not(Box::new(equal(
                            int32_var(Variable(11)),
                            int32_literal(0),
                        )))),
                    )),
                ),
            ),
        );
        assert!(propositions_are_alpha_equal(&left, &right));

        let changed_free = forall(
            11,
            crate::kernel::quantifiers::test_exists(
                "right".into(),
                Variable(12),
                Sort::Bitvector32,
                equal(int32_var(Variable(11)), int32_var(Variable(1_001))),
            ),
        );
        assert!(!propositions_are_alpha_equal(&left, &changed_free));
    }

    #[test]
    fn alpha_identity_rejects_sort_quantifier_and_nonbinder_changes() {
        let body = equal(int32_var(Variable(7)), int32_literal(3));
        let renamed = equal(int32_var(Variable(8)), int32_literal(3));
        assert!(propositions_are_alpha_equal(
            &forall(7, body.clone()),
            &forall(8, renamed)
        ));
        let integer = crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(8),
            Sort::Integer,
            body.clone(),
        );
        assert!(!propositions_are_alpha_equal(
            &forall(8, body.clone()),
            &integer
        ));
        let exists = crate::kernel::quantifiers::test_exists(
            "x".into(),
            Variable(8),
            Sort::Bitvector32,
            body.clone(),
        );
        assert!(!propositions_are_alpha_equal(
            &forall(8, body.clone()),
            &exists
        ));
        assert!(!propositions_are_alpha_equal(
            &forall(7, body),
            &forall(8, equal(int32_var(Variable(8)), int32_literal(4))),
        ));
        assert!(!propositions_are_alpha_equal(
            &Proposition::Predicate {
                name: "unsupported-left".into(),
                arguments: Vec::new(),
            },
            &Proposition::Predicate {
                name: "unsupported-right".into(),
                arguments: Vec::new(),
            },
        ));
    }

    #[test]
    fn alpha_identity_tracks_shadowing_through_every_logical_connective() {
        let make = |outer: u64, inner: u64, witness: u64| {
            forall(
                outer,
                Proposition::And(
                    Box::new(equal(int32_var(Variable(outer)), int32_literal(0))),
                    Box::new(Proposition::Or(
                        Box::new(Proposition::Implies(
                            Box::new(crate::kernel::quantifiers::test_exists(
                                "witness".into(),
                                Variable(inner),
                                Sort::Bitvector32,
                                Proposition::Not(Box::new(equal(
                                    int32_var(Variable(witness)),
                                    int32_literal(1),
                                ))),
                            )),
                            Box::new(equal(int32_var(Variable(outer)), int32_literal(2))),
                        )),
                        Box::new(Proposition::Not(Box::new(equal(
                            int32_var(Variable(outer)),
                            int32_literal(3),
                        )))),
                    )),
                ),
            )
        };
        assert!(propositions_are_alpha_equal(
            &make(1, 1, 1),
            &make(11, 11, 11)
        ));
        assert!(!propositions_are_alpha_equal(
            &make(1, 1, 1),
            &make(11, 12, 11)
        ));
    }

    #[test]
    fn alpha_identity_keeps_memory_versions_distinct() {
        let pointer = Address::new("identity-version".into(), AddressOffset::constant(0));
        let left_memory = SymbolicMemory::new().with_block("identity-version", 8);
        let right_memory = left_memory.clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(9),
        );
        let left = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: left_memory.clone(),
            base: pointer.clone(),
            bytes: crate::kernel::StoredMachineTerm::from(1),
            wide: false,
        };
        let same = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: left_memory,
            base: pointer.clone(),
            bytes: crate::kernel::StoredMachineTerm::from(1),
            wide: false,
        };
        let changed = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: right_memory,
            base: pointer,
            bytes: crate::kernel::StoredMachineTerm::from(1),
            wide: false,
        };
        assert!(propositions_are_alpha_equal(&left, &same));
        assert!(!propositions_are_alpha_equal(&left, &changed));
    }

    #[test]
    fn alpha_identity_matches_registered_and_spelled_load_at_one_version() {
        let pointer = Address::new(
            "identity-registered-load".into(),
            AddressOffset::constant(0),
        );
        let before = crate::kernel::ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("identity-registered-load", 8))
            .begin_function_entry_memory();
        let read_pair = |point: &crate::kernel::ProgramPoint| {
            let kind = crate::kernel::LoadKind::Int32;
            let load = crate::kernel::load_variable_for_cell_with_origin(
                point,
                &pointer,
                kind,
                kind.byte_width(),
                point,
            );
            let (registered_point, registered_pointer) =
                crate::kernel::registered_load_point_for_variable(&load)
                    .expect("registered load should retain its exact version");
            let spelled = equal(
                read_word(registered_point, registered_pointer, kind),
                int32_literal(7),
            );
            let named = equal(int32_var(load), int32_literal(7));
            (spelled, named)
        };
        let (spelled, named) = read_pair(&before.program_point());
        assert_eq!(
            proposition_identity_key(&spelled).expect("spelled read has an identity"),
            proposition_identity_key(&named).expect("registered read has an identity")
        );

        let changed_memory = before.memory().clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(9),
        );
        let after = before.with_memory(changed_memory);
        let (changed_spelled, changed_named) = read_pair(&after.program_point());
        assert!(propositions_are_alpha_equal(
            &changed_spelled,
            &changed_named
        ));
        assert!(!propositions_are_alpha_equal(&spelled, &changed_named));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/fact_keys/proposition_identity_tests.rs");
    }
}

/// Exact alpha identity for fold equalities whose C payload contains loads.
/// Retained state handles make each load part of the key while the
/// pointer visitor canonicalizes fold-bound C variables by ordinal.
fn state_alpha_proposition_key(proposition: &Proposition) -> Option<(AlphaPropositionKey, usize)> {
    let mut environment = fold_keys::bindings();
    let key = alpha_proposition_key_with_bindings::<true>(proposition, &mut environment, &mut 0)?;
    Some((key, environment.work_units))
}

fn alpha_proposition_key_with_bindings<const ALLOW_LOADS: bool>(
    proposition: &Proposition,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaPropositionKey> {
    alpha_work_checkpoint(bindings, 1)?;
    #[cfg(test)]
    ALPHA_PROPOSITION_KEY_VISITS.with(|visits| visits.set(visits.get() + 1));

    let binary = |left: &Proposition,
                  right: &Proposition,
                  bindings: &mut AlphaBindings,
                  next_binder: &mut usize|
     -> Option<(Box<AlphaPropositionKey>, Box<AlphaPropositionKey>)> {
        let left = Box::new(alpha_proposition_key_with_bindings::<ALLOW_LOADS>(
            left,
            bindings,
            next_binder,
        )?);
        let right = Box::new(alpha_proposition_key_with_bindings::<ALLOW_LOADS>(
            right,
            bindings,
            next_binder,
        )?);
        Some((left, right))
    };
    Some(match proposition {
        Proposition::Equal(Term::Bitvector32(left), Term::Bitvector32(right)) => {
            AlphaPropositionKey::EqualBitvector(
                alpha_machine_key::<ALLOW_LOADS>(left.operand_view(), bindings, next_binder)?,
                alpha_machine_key::<ALLOW_LOADS>(right.operand_view(), bindings, next_binder)?,
            )
        }
        Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) => {
            AlphaPropositionKey::EqualAlgebraic(
                alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(
                    left.old_form(),
                    bindings,
                    next_binder,
                )?,
                alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(
                    right.old_form(),
                    bindings,
                    next_binder,
                )?,
            )
        }
        Proposition::ConditionIs(condition, value) => AlphaPropositionKey::Condition(
            alpha_condition_view_key::<ALLOW_LOADS>(
                condition.producer_view(),
                bindings,
                next_binder,
            )?,
            *value,
        ),
        Proposition::Predicate { name, arguments } => {
            AlphaPropositionKey::Predicate {
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        alpha_work_checkpoint(bindings, 1)?;
                        Some(match argument {
                            Term::ExecutionState(_) if bindings.checked_state_binder.is_some() => {
                                // The memory index does not describe variables in
                                // the state's locals or resources.
                                return None;
                            }
                            Term::ExecutionState(state) => {
                                AlphaPredicateArgumentKey::StateMemory(alpha_retained_state_key(
                                    &crate::kernel::intern_memory_ref(state.memory()),
                                    bindings,
                                )?)
                            }
                            Term::ArrayReadPoint(point) => {
                                AlphaPredicateArgumentKey::Memory(alpha_point_key(point, bindings)?)
                            }
                            Term::ProgramValue(value) => AlphaPredicateArgumentKey::Value(
                                alpha_retained_program_value_key::<ALLOW_LOADS>(
                                    value.retained(),
                                    bindings,
                                    next_binder,
                                )?,
                            ),
                            Term::Integer(value) => {
                                let key = if let Some(root) = value.root()
                                    && (root.is_mathematical_integer()
                                        || root.is_integer_observation_arithmetic())
                                {
                                    fold_keys::integer_operand_key(root, bindings, next_binder)?
                                } else {
                                    alpha_integer_key_with_bindings(
                                        value.old_form(),
                                        bindings,
                                        next_binder,
                                    )?
                                };
                                AlphaPredicateArgumentKey::Integer(key)
                            }
                            Term::Algebraic(value) => AlphaPredicateArgumentKey::Algebraic(
                                alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(
                                    value.old_form(),
                                    bindings,
                                    next_binder,
                                )?,
                            ),
                            _ => return None,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            }
        }
        Proposition::MemoryReadDefined {
            memory,
            pointer,
            value_type,
            ..
        } => {
            if !ALLOW_LOADS {
                return None;
            }
            bindings.raw_state_load_seen = true;
            let prior_state_aware = bindings.state_aware;
            bindings.state_aware = true;
            let key = (|| -> Option<AlphaPropositionKey> {
                alpha_work_checkpoint(bindings, 1)?;
                let retained_state = crate::kernel::intern_memory_ref(memory);
                Some(AlphaPropositionKey::MemoryReadDefined {
                    memory: AlphaStateKey {
                        key: AlphaStateIdentity::Memory(
                            retained_state.local_read_definedness_identity(pointer),
                        ),
                        _state: retained_state.clone(),
                    },
                    pointer: alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
                        pointer,
                        bindings,
                        next_binder,
                    )?,
                    value_type: *value_type,
                })
            })();
            bindings.state_aware = prior_state_aware;
            key?
        }
        Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            wide,
            ..
        } => {
            if !ALLOW_LOADS {
                return None;
            }
            bindings.raw_state_load_seen = true;
            // A wide (64-bit span) range keys like a narrow one, with its
            // width kind kept in the key so the two never alpha-match.
            // Loadability is an explicit checked premise, so its memory
            // state is part of the alpha identity.  Raw MemoryLoad terms
            // keep the existing state-blind selection behavior above;
            // only this atom temporarily enables the exact registered-load
            // representation for its selected pointer and width.
            let prior_state_aware = bindings.state_aware;
            bindings.state_aware = true;
            let key = (|| -> Option<AlphaPropositionKey> {
                alpha_work_checkpoint(bindings, 1)?;
                let retained_state = crate::kernel::intern_memory_ref(memory);
                Some(AlphaPropositionKey::MemoryLoadable {
                    memory: alpha_retained_state_key(&retained_state, bindings)?,
                    base: alpha_pointer_key_with_bindings::<ALLOW_LOADS>(
                        base,
                        bindings,
                        next_binder,
                    )?,
                    bytes: alpha_machine_key::<ALLOW_LOADS>(
                        bytes.operand_view(),
                        bindings,
                        next_binder,
                    )?,
                    wide: *wide,
                })
            })();
            bindings.state_aware = prior_state_aware;
            key?
        }
        // Quantifier binders are already numbered by height. Keep the
        // resource values exact, including their pointer representations.
        Proposition::ResourceContains { parent, child } => {
            AlphaPropositionKey::ResourceContains(parent.clone(), child.clone())
        }
        Proposition::And(left, right) => {
            let (left, right) = binary(left, right, bindings, next_binder)?;
            AlphaPropositionKey::And(left, right)
        }
        Proposition::Or(left, right) => {
            let (left, right) = binary(left, right, bindings, next_binder)?;
            AlphaPropositionKey::Or(left, right)
        }
        Proposition::Implies(left, right) => {
            let (left, right) = binary(left, right, bindings, next_binder)?;
            AlphaPropositionKey::Implies(left, right)
        }
        Proposition::Not(body) => AlphaPropositionKey::Not(Box::new(
            alpha_proposition_key_with_bindings::<ALLOW_LOADS>(body, bindings, next_binder)?,
        )),
        Proposition::ForAll {
            var, sort, body, ..
        }
        | Proposition::Exists {
            var, sort, body, ..
        } => {
            let ordinal = *next_binder;
            *next_binder = (*next_binder).checked_add(1)?;
            let body = if *sort == Sort::Integer {
                let prior = bindings.integer.insert(**var, ordinal);
                let parent_scope = bindings.integer_scope;
                let integer_scope = bindings.next_scope_id;
                bindings.next_scope_id = bindings.next_scope_id.checked_add(1)?;
                bindings.integer_scope = integer_scope;
                let body =
                    alpha_proposition_key_with_bindings::<ALLOW_LOADS>(body, bindings, next_binder);
                bindings.integer_scope = parent_scope;
                if let Some(prior) = prior {
                    bindings.integer.insert(**var, prior);
                } else {
                    bindings.integer.remove(var);
                }
                body
            } else if matches!(sort, Sort::Algebraic(_)) {
                let prior = bindings.algebraic.insert(**var, ordinal);
                let parent_scope = bindings.bitvector_scope;
                bindings.bitvector_scope = bindings.next_scope_id;
                bindings.next_scope_id = bindings.next_scope_id.checked_add(1)?;
                let body =
                    alpha_proposition_key_with_bindings::<ALLOW_LOADS>(body, bindings, next_binder);
                bindings.bitvector_scope = parent_scope;
                if let Some(prior) = prior {
                    bindings.algebraic.insert(**var, prior);
                } else {
                    bindings.algebraic.remove(var);
                }
                body
            } else {
                let prior = bindings.bitvector.insert(**var, ordinal);
                let parent_scope = bindings.bitvector_scope;
                let bitvector_scope = bindings.next_scope_id;
                bindings.next_scope_id = bindings.next_scope_id.checked_add(1)?;
                bindings.bitvector_scope = bitvector_scope;
                let body =
                    alpha_proposition_key_with_bindings::<ALLOW_LOADS>(body, bindings, next_binder);
                bindings.bitvector_scope = parent_scope;
                if let Some(prior) = prior {
                    bindings.bitvector.insert(**var, prior);
                } else {
                    bindings.bitvector.remove(var);
                }
                body
            };
            let body = Box::new(body?);
            if matches!(proposition, Proposition::ForAll { .. }) {
                AlphaPropositionKey::ForAll(sort.clone(), body)
            } else {
                AlphaPropositionKey::Exists(sort.clone(), body)
            }
        }
        _ => return None,
    })
}

/// The alpha-invariant bucket key of a quantified proposition, or of an
/// implication chain whose final consequent is quantified. Guarded
/// quantifiers such as `result == 1 implies forall (k) { ... }` are
/// independently lowered with fresh binders by a `have` and by the claim it
/// discharges; indexing the whole chain lets an explicit `close()` find
/// the alpha-equivalent fact without a derivation search.
pub(crate) fn quantified_equivalence_index_key(
    proposition: &Proposition,
) -> Option<QuantifiedEquivalenceKey> {
    if !matches!(
        implication_chain_conclusion(proposition),
        Proposition::ForAll { .. } | Proposition::Exists { .. }
    ) {
        return None;
    }
    let comparison = super::term_rewrite::TermRewrite::arithmetic_comparison(proposition);
    if crate::instrumentation::deadline_exceeded() {
        return None;
    }
    alpha_proposition_key::<true>(
        comparison.as_ref().unwrap_or(proposition),
        &mut BTreeMap::new(),
        &mut 0,
    )
    .map(QuantifiedEquivalenceKey)
}

/// The final consequent of a (possibly empty) implication chain. The walk
/// visits only the chain's connective spine.
pub(crate) fn implication_chain_conclusion(mut proposition: &Proposition) -> &Proposition {
    while let Proposition::Implies(_, consequent) = proposition {
        proposition = consequent;
    }
    proposition
}

/// Compare only quantified propositions containing a loadability atom using
/// the checked, state-aware alpha representation. `None` means neither
/// proposition needs this path; `Some(false)` is a fail-closed mismatch,
/// including unsupported or exhausted key construction.
pub(crate) fn state_quantified_alpha_equivalent(
    left: &Proposition,
    right: &Proposition,
) -> Option<bool> {
    let left_has = checked_proposition_contains_memory_loadability(left);
    let right_has = checked_proposition_contains_memory_loadability(right);
    match (left_has, right_has) {
        (Ok(false), Ok(false)) => return None,
        (Ok(false), Ok(true)) | (Ok(true), Ok(false)) | (Err(()), _) | (_, Err(())) => {
            return Some(false);
        }
        (Ok(true), Ok(true)) => {}
    }
    let same_quantifier = match (left, right) {
        (Proposition::ForAll { .. }, Proposition::ForAll { .. }) => true,
        // The display name is not part of proposition identity.  In
        // particular, a root existential that carries an exact loadability
        // payload must match after lowering chooses a different witness
        // spelling, just as it does in the shared alpha key.
        (Proposition::Exists { .. }, Proposition::Exists { .. }) => true,
        _ => false,
    };
    if !same_quantifier {
        return Some(false);
    }
    let Some((left_key, left_work)) = state_alpha_proposition_key(left) else {
        return Some(false);
    };
    let Some((right_key, right_work)) = state_alpha_proposition_key(right) else {
        return Some(false);
    };
    if crate::instrumentation::deadline_exceeded_with_work(left_work.saturating_add(right_work)) {
        return Some(false);
    }
    Some(left_key == right_key && predicate_states_share_storage(left, right))
}

/// Compare a selected machine-integer universal with exact retained memory identities.
/// Bound occurrences in memory require the existing state substitution path;
/// this route uses only indexed absence and one active machine binder. Nested
/// loaded binders and unindexed states keep the existing structural matcher.
pub(crate) fn selected_state_quantified_alpha_equivalent(
    left: &Proposition,
    right: &Proposition,
) -> Option<bool> {
    let key = |proposition: &Proposition| {
        let Proposition::ForAll { var, sort, .. } = proposition else {
            return None;
        };
        if !matches!(
            sort.machine_integer_type(),
            Some(
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64
            )
        ) {
            return None;
        }
        let mut bindings = fold_keys::bindings();
        bindings.checked_state_binder = Some(**var);
        let key = alpha_proposition_key_with_bindings::<true>(proposition, &mut bindings, &mut 0)?;
        Some((key, bindings.work_units))
    };
    let (left_key, left_work) = key(left)?;
    let (right_key, right_work) = key(right)?;
    if crate::instrumentation::deadline_exceeded_with_work(left_work.saturating_add(right_work)) {
        return Some(false);
    }
    Some(left_key == right_key && predicate_states_share_storage(left, right))
}

/// The alpha key checks a predicate's state memory through exact interning.
/// Recheck its non-memory state before treating key equality as fact
/// equivalence. Shared persistent storage and independently built empty
/// environments compare in O(1); other constructions fail closed.
pub(crate) fn predicate_states_share_storage(left: &Proposition, right: &Proposition) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return false;
        }
        match (left, right) {
            (Proposition::And(a, b), Proposition::And(c, d))
            | (Proposition::Or(a, b), Proposition::Or(c, d))
            | (Proposition::Implies(a, b), Proposition::Implies(c, d)) => {
                pending.push((a, c));
                pending.push((b, d));
            }
            (Proposition::ForAll { body: a, .. }, Proposition::ForAll { body: b, .. })
            | (Proposition::Exists { body: a, .. }, Proposition::Exists { body: b, .. })
            | (Proposition::Not(a), Proposition::Not(b)) => pending.push((a, b)),
            (
                Proposition::Predicate { arguments: a, .. },
                Proposition::Predicate { arguments: b, .. },
            ) => {
                if a.len() != b.len() {
                    return false;
                }
                for (a, b) in a.iter().zip(b) {
                    match (a, b) {
                        (Term::ExecutionState(a), Term::ExecutionState(b)) => {
                            if !a.shares_non_memory_storage_with(b) {
                                return false;
                            }
                        }
                        (Term::ExecutionState(_), _) | (_, Term::ExecutionState(_)) => {
                            return false;
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    true
}

fn checked_proposition_contains_memory_loadability(proposition: &Proposition) -> Result<bool, ()> {
    if crate::instrumentation::deadline_exceeded_with_work(1) {
        return Err(());
    }
    match proposition {
        Proposition::MemoryLoadable { .. } | Proposition::MemoryReadDefined { .. } => Ok(true),
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            Ok(checked_proposition_contains_memory_loadability(left)?
                || checked_proposition_contains_memory_loadability(right)?)
        }
        Proposition::Not(body)
        | Proposition::ForAll { body, .. }
        | Proposition::Exists { body, .. } => checked_proposition_contains_memory_loadability(body),
        _ => Ok(false),
    }
}

/// Exact alpha identity for the memory-free logical fragment. Unlike the
/// state-blind selection key, this refuses all explicit and registered
/// loads; no state contents or memory relations are inspected.
pub(crate) fn memory_free_quantified_key(
    proposition: &Proposition,
) -> Option<QuantifiedEquivalenceKey> {
    if !matches!(
        proposition,
        Proposition::ForAll { .. } | Proposition::Exists { .. }
    ) {
        return None;
    }
    alpha_proposition_key::<false>(proposition, &mut BTreeMap::new(), &mut 0)
        .map(QuantifiedEquivalenceKey)
}

#[cfg(test)]
mod integer_alpha_scaling_tests {
    use super::*;
    use crate::kernel::test_terms::{int32_literal, integer_to_machine, shared_machine};
    use crate::kernel::{SharedIntegerRangeEndpoint, SharedIntegerTerm};
    use std::collections::hash_map::DefaultHasher;

    /// The alpha key of a machine root with `bound` as the first binders in scope.
    fn root_key(root: &KernelTerm, bound: &[Variable]) -> Option<AlphaMachineKey> {
        let mut bindings = fold_keys::bindings();
        for (index, variable) in bound.iter().enumerate() {
            bindings.integer.insert(*variable, index);
            bindings.bitvector.insert(*variable, index);
            bindings.algebraic.insert(*variable, index);
        }
        alpha_machine_key::<false>(
            crate::kernel::MachineOperandView::Shared(root),
            &mut bindings,
            &mut bound.len(),
        )
    }
    use std::hash::{Hash, Hasher};

    #[test]
    fn scalar_alpha_keys_keep_word_identity_and_bound_variable_ordinals() {
        use crate::kernel::{KernelTermExport, MachineOperandView, VerificationSession};
        use MachineIntegerType::{Int8, Int32, Int64, UInt32, UInt64, UInt128};

        let _session = VerificationSession::enter();
        let binder = Variable(1_029_533);
        let exports = KernelTermExport::machine_export_count();
        let check = |root: KernelTerm, expected| {
            let mut bindings = fold_keys::bindings();
            bindings.bitvector.insert(binder, 3);
            let key = alpha_machine_key::<false>(
                MachineOperandView::Shared(&root),
                &mut bindings,
                &mut 4,
            )
            .unwrap();
            assert_eq!(key.nodes, vec![AlphaMachineNode::Leaf(expected)]);
            assert_eq!(bindings.work_units, 2);
        };
        for format in [Int32, UInt32] {
            check(
                KernelTerm::machine_word(format, u32::MAX.into()),
                AlphaBitvectorKey::Constant(u32::MAX),
            );
        }
        check(
            KernelTerm::machine_word(Int64, u64::MAX.into()),
            AlphaBitvectorKey::Int64Constant(-1),
        );
        check(
            KernelTerm::machine_word(UInt64, u64::MAX.into()),
            AlphaBitvectorKey::UInt64Constant(u64::MAX),
        );
        for format in [Int8, UInt128] {
            let bits = format.format().mask();
            check(
                KernelTerm::machine_word(format, bits),
                AlphaBitvectorKey::MachineIntegerConstant(
                    crate::kernel::MachineIntegerConstant::from_term_bits(format.format(), bits),
                ),
            );
        }
        check(
            crate::kernel::test_terms::machine_variable(UInt32, binder),
            AlphaBitvectorKey::Variable(AlphaVariableKey::Bound(3)),
        );
        assert!(root_key(&KernelTerm::written_machine_literal(Int8, 256), &[]).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn integer_function_applications_key_universals_up_to_their_binder() {
        let universal = |binder, function: &str| {
            let applied =
                IntegerTerm::PureFunctionApplication(crate::kernel::SharedPureApplication::intern(
                    function.into(),
                    vec![crate::kernel::PureFunctionArgument::Integer(
                        IntegerTerm::var(Variable(binder)).into(),
                    )],
                ));
            crate::kernel::quantifiers::test_forall(
                Default::default(),
                Variable(binder),
                Sort::Integer,
                Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::GreaterEqual
                        .written(applied.into(), IntegerTerm::constant_i64(0).into()),
                    true,
                ),
            )
        };
        let key = |proposition: &Proposition| {
            quantified_equivalence_index_key(proposition).expect("the universal has a key")
        };
        assert!(key(&universal(900, "sq")) == key(&universal(901, "sq")));
        assert!(key(&universal(900, "sq")) != key(&universal(900, "cube")));
    }

    #[test]
    fn alpha_integer_keys_compare_and_hash_linearly_for_shared_dags() {
        for depth in [8, 16, 32, 64] {
            let build = |variable| {
                let mut term = IntegerTerm::var(Variable(variable));
                for _ in 0..depth {
                    term = IntegerTerm::add(term.clone(), term.clone());
                }
                term
            };
            let left =
                alpha_integer_key(&build(70_000), &mut BTreeMap::from([(Variable(70_000), 0)]))
                    .unwrap();
            let right =
                alpha_integer_key(&build(71_000), &mut BTreeMap::from([(Variable(71_000), 0)]))
                    .unwrap();
            assert_eq!(left, right);
            let mut left_hash = DefaultHasher::new();
            let mut right_hash = DefaultHasher::new();
            left.hash(&mut left_hash);
            right.hash(&mut right_hash);
            assert_eq!(left_hash.finish(), right_hash.finish());
        }
    }

    #[test]
    fn alpha_integer_to_machine_keys_rename_math_binders_and_include_destination() {
        let make = |variable, destination| {
            integer_to_machine(
                destination,
                SharedIntegerTerm::from(IntegerTerm::Variable(variable)),
            )
        };
        let left = make(Variable(881), MachineIntegerType::Int32);
        let right = make(Variable(882), MachineIntegerType::Int32);
        let renamed_left = root_key(&left, &[Variable(881)]);
        let renamed_right = root_key(&right, &[Variable(882)]);
        assert!(renamed_left.is_some());
        assert_eq!(renamed_left, renamed_right);
        assert_ne!(
            renamed_left,
            root_key(
                &make(Variable(882), MachineIntegerType::UInt32),
                &[Variable(882)],
            )
        );
    }

    #[test]
    fn wide_cast_alpha_keys_include_source_and_destination_and_rename_operands() {
        let make = |variable, source, destination| {
            crate::kernel::test_terms::machine_variable(source, variable)
                .checking_machine_cast(source, destination)
        };
        let key = |variable, source, destination| {
            root_key(&make(variable, source, destination), &[variable]).unwrap()
        };
        let left = key(
            Variable(149_007),
            MachineIntegerType::Int64,
            MachineIntegerType::Int128,
        );
        assert_eq!(
            left,
            key(
                Variable(149_008),
                MachineIntegerType::Int64,
                MachineIntegerType::Int128
            )
        );
        assert_ne!(
            left,
            key(
                Variable(149_007),
                MachineIntegerType::UInt64,
                MachineIntegerType::Int128
            )
        );
        assert_ne!(
            left,
            key(
                Variable(149_007),
                MachineIntegerType::Int64,
                MachineIntegerType::UInt128
            )
        );
    }
    fn integer_key_test_fold(
        accumulator: Variable,
        initial: IntegerTerm,
        body: IntegerTerm,
    ) -> IntegerTerm {
        IntegerTerm::range_fold(
            crate::kernel::IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::constant_i64(2).into(),
            },
            initial,
            accumulator,
            Variable(919),
            body,
        )
    }

    #[test]
    fn integer_fold_alpha_key_distinguishes_free_and_bound_shared_nodes() {
        let x = Variable(917);
        let y = Variable(918);
        let bound = integer_key_test_fold(x, IntegerTerm::var(x), IntegerTerm::var(x));
        let free = integer_key_test_fold(y, IntegerTerm::var(x), IntegerTerm::var(x));
        let renamed = integer_key_test_fold(y, IntegerTerm::var(x), IntegerTerm::var(y));
        let key = |term| alpha_integer_key(term, &mut BTreeMap::new()).unwrap();
        assert_ne!(
            key(&bound),
            key(&free),
            "body occurrence changes meaning at binder"
        );
        assert_eq!(
            key(&bound),
            key(&renamed),
            "renaming a binder preserves meaning"
        );
    }

    #[test]
    fn integer_fold_alpha_key_restores_shadowed_outer_bindings() {
        let x = Variable(917);
        let mut bindings = BTreeMap::from([(x, 0), (Variable(919), 1)]);
        let original = bindings.clone();
        let fold = integer_key_test_fold(x, IntegerTerm::var(x), IntegerTerm::var(x));
        alpha_integer_key(&fold, &mut bindings).unwrap();
        assert_eq!(bindings, original);
    }

    #[test]
    fn integer_fold_alpha_key_keeps_machine_and_integer_binders_distinct() {
        let accumulator = Variable(50_001);
        let item = Variable(50_002);
        let index = crate::kernel::IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::from_shared(int32_literal(0)).unwrap(),
            end: SharedIntegerRangeEndpoint::from_shared(int32_literal(1)).unwrap(),
        };
        let body = |variable| {
            IntegerTerm::Machine(shared_machine(
                MachineIntegerType::Int32,
                integer_to_machine(
                    MachineIntegerType::Int32,
                    SharedIntegerTerm::from(IntegerTerm::var(variable)),
                ),
            ))
        };
        let captures_accumulator = IntegerTerm::range_fold(
            index.clone(),
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            body(accumulator),
        );
        let captures_free_integer = IntegerTerm::range_fold(
            index,
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            body(item),
        );
        let key = |term| alpha_integer_key(term, &mut BTreeMap::new()).unwrap();
        assert_ne!(
            key(&captures_accumulator),
            key(&captures_free_integer),
            "an Int32 item binder must not bind an Integer variable with the same id"
        );
    }

    fn shared_endpoint_fold(
        variable: Variable,
        format: MachineIntegerType,
        depth: usize,
    ) -> IntegerTerm {
        use crate::kernel::{KernelTerm, KernelTermImport, MachineBinaryOp};
        let payload: SharedIntegerTerm = IntegerTerm::var(variable).into();
        let mut root =
            KernelTerm::integer_to_machine(format, KernelTermImport::default().integer(&payload))
                .unwrap();
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let endpoint = SharedIntegerRangeEndpoint::from_shared(
            root.with_machine_observation_type(MachineIntegerType::Int32),
        )
        .unwrap();
        assert!(!endpoint.machine_operand().has_boxed_operand());
        let index = if format == MachineIntegerType::UInt64 {
            crate::kernel::IntegerRangeFoldIndex::UInt64 {
                start: endpoint.clone(),
                end: endpoint,
            }
        } else {
            crate::kernel::IntegerRangeFoldIndex::Int32 {
                start: endpoint.clone(),
                end: endpoint,
            }
        };
        IntegerTerm::RangeFold {
            index,
            initial: IntegerTerm::constant_i64(0).into(),
            accumulator: Variable(997998),
            item: variable,
            body: IntegerTerm::var(Variable(997998)).into(),
        }
    }

    #[test]
    fn shared_endpoint_alpha_keys_preserve_conversions_and_outer_scope() {
        use crate::kernel::{KernelTermExport, VerificationSession};
        let _session = VerificationSession::enter();
        let a = Variable(997001);
        let b = Variable(997002);
        let mut keys = Vec::new();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let left = shared_endpoint_fold(a, format, 3);
            let right = shared_endpoint_fold(b, format, 3);
            let exports = KernelTermExport::machine_export_count();
            let key = alpha_integer_key(&left, &mut BTreeMap::from([(a, 0)])).unwrap();
            assert_eq!(
                key,
                alpha_integer_key(&right, &mut BTreeMap::from([(b, 0)])).unwrap()
            );
            assert_ne!(
                key,
                alpha_integer_key(&right, &mut BTreeMap::from([(a, 0)])).unwrap(),
                "endpoints stay in outer scope even when the item binder uses that name"
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            keys.push(key);
        }
        assert_ne!(keys[0], keys[1], "index width remains part of identity");
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/fact_keys/integer_alpha_scaling_tests.rs");
    }
}

#[cfg(test)]
mod memory_state_alpha_tests {
    use super::*;
    use crate::kernel::test_terms::{
        int32_literal, int32_var, read_word, root_condition, scale_int32, shared_machine,
    };
    use crate::kernel::{
        IntegerRangeFoldIndex, ProgramValue, SharedIntegerRangeEndpoint, SharedIntegerTerm,
        SymbolicMemory,
    };

    #[test]
    fn alpha_float_conversions_keep_the_source_bits_and_refuse_binary_operations() {
        use crate::kernel::{
            FloatBinaryOperator, KernelFloatType, KernelTermExport, MachineOperandView,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let negative_zero = format
            .literal_at(MachineIntegerType::UInt32, 1 << 31)
            .unwrap();
        let negated = KernelTerm::float_negate(format, negative_zero.clone()).unwrap();
        let conversion = KernelTerm::numeric_float_convert(
            ProgramType::Int32,
            ProgramType::Float32,
            negated.clone(),
        )
        .unwrap();
        let binary =
            KernelTerm::float_binary(format, FloatBinaryOperator::Add, [negative_zero, negated])
                .unwrap();
        let exports = KernelTermExport::float_export_count();
        let machine_exports = KernelTermExport::machine_export_count();
        let key = |root: &KernelTerm| {
            alpha_machine_key::<false>(
                MachineOperandView::Shared(root),
                &mut fold_keys::bindings(),
                &mut 0,
            )
        };
        assert_eq!(
            key(&conversion),
            Some(AlphaMachineKey {
                nodes: vec![
                    AlphaMachineNode::Leaf(AlphaBitvectorKey::Constant(1 << 31)),
                    AlphaMachineNode::FloatNegate(ProgramType::Float32, 0),
                    AlphaMachineNode::FloatConversion(ProgramType::Float32, ProgramType::Int32, 1),
                ],
                root: 2,
            })
        );
        assert_eq!(key(&binary), None);
        assert_eq!(KernelTermExport::float_export_count(), exports);
        assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
    }

    #[test]
    fn equality_overflow_and_loadable_counts_keep_the_selected_word_graph() {
        use crate::kernel::{
            KernelTermExport, MachineOperandView as V, OverflowOperation, StoredMachineTerm,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let id = Variable(1_029_531);
        let variable = int32_var(id);
        let word = KernelTerm::machine_word_call(
            format,
            "bound".into(),
            vec![variable.clone(), variable.clone()],
        );
        let field = StoredMachineTerm::new(format, word.clone());
        let one = int32_literal(1);
        let equality = Proposition::Equal(
            Term::Bitvector32(field.clone()),
            Term::Bitvector32(StoredMachineTerm::new(format, one.clone())),
        );
        let guard = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [V::Shared(&word), V::Shared(&one)],
        );
        let overflow = Proposition::condition_is(guard, false);
        let loadable = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: SymbolicMemory::new(),
            base: Address::symbolic(Variable(1_029_532)),
            bytes: field.clone(),
            wide: false,
        };
        let exports = KernelTermExport::machine_export_count();
        let key = |fact: &Proposition| {
            let mut bindings = fold_keys::bindings();
            bindings.bitvector.insert(id, 4);
            alpha_proposition_key_with_bindings::<true>(fact, &mut bindings, &mut 5).unwrap()
        };
        let AlphaPropositionKey::EqualBitvector(lhs, rhs) = key(&equality) else {
            panic!("equality key")
        };
        assert_eq!(
            lhs,
            AlphaMachineKey {
                root: 1,
                nodes: vec![
                    AlphaMachineNode::Leaf(AlphaBitvectorKey::Variable(AlphaVariableKey::Bound(4))),
                    AlphaMachineNode::WordCall("bound".into(), vec![0, 0]),
                ],
            }
        );
        assert_eq!(
            rhs.nodes,
            vec![AlphaMachineNode::Leaf(AlphaBitvectorKey::Constant(1))]
        );
        assert_eq!(
            key(&overflow),
            AlphaPropositionKey::Condition(
                AlphaConditionKey::Overflow(format, OverflowOperation::Add, lhs.clone(), rhs),
                false,
            )
        );
        let AlphaPropositionKey::MemoryLoadable { bytes, wide, .. } = key(&loadable) else {
            panic!("count key")
        };
        assert!(!wide);
        assert_eq!(bytes, lhs);
        assert!(alpha_proposition_key::<false>(&loadable, &mut BTreeMap::new(), &mut 0).is_none());
        assert!(!field.has_written_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn nested_word_call_keys_keep_calls_and_selected_reads_cold() {
        use crate::kernel::{MachineOperandView, ProgramPoint, WrittenWordSlot};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let pointer = Address::symbolic(Variable(1_029_529));
        let kind = LoadKind::of_type(ProgramType::Int64).unwrap();
        let read = crate::kernel::WrittenMachineRead::named(point, Box::new(pointer.clone()), kind);
        let address = WrittenWordSlot::Address(
            Box::new(pointer),
            crate::kernel::primitives::AddressObjectClass::NONE,
            Default::default(),
        );
        let nested = WrittenWordSlot::untyped_call(
            "inner_alpha_word".into(),
            [WrittenWordSlot::Read(read, Default::default()), address],
        );
        let retained = KernelTerm::written_word_call(format, "outer_alpha_word".into(), [nested]);
        let Some((_, [WrittenWordSlot::Call(child)])) = retained.node().written_word_slots() else {
            panic!("nested written call");
        };
        let (
            _,
            [
                WrittenWordSlot::Read(_, read_output),
                WrittenWordSlot::Address(_, _, address_output),
            ],
        ) = child.parts()
        else {
            panic!("selected read and address");
        };

        let mut shared = fold_keys::bindings();
        let key =
            alpha_machine_key::<true>(MachineOperandView::Shared(&retained), &mut shared, &mut 0)
                .unwrap();
        assert_eq!(key.root, 3);
        assert!(matches!(key.nodes.as_slice(), [
            AlphaMachineNode::Leaf(AlphaBitvectorKey::RegisteredLoad(_)),
            AlphaMachineNode::Leaf(AlphaBitvectorKey::Address(_)),
            AlphaMachineNode::WordCall(inner, args),
            AlphaMachineNode::WordCall(outer, children),
        ] if inner == "inner_alpha_word" && args.as_slice() == [0, 1]
            && outer == "outer_alpha_word" && children.as_slice() == [2]));
        assert!(shared.raw_state_load_seen);
        let mut memory_free = AlphaBindings {
            state_aware: false,
            ..fold_keys::bindings()
        };
        assert_eq!(
            alpha_machine_key::<false>(
                MachineOperandView::Shared(&retained),
                &mut memory_free,
                &mut 0
            ),
            None,
        );
        assert!(!retained.node().written_call_has_native_output());
        assert!(!child.has_native_output());
        assert!(read_output.get().is_none());
        assert!(address_output.get().is_none());
    }

    // TODO(M5-delete): needs root API for a written mixed call slot
    // (`WrittenWordSlot::MixedCall`); `owned_written_machine_operand` takes the
    // written word.
    #[test]
    fn alpha_call_keys_keep_boxed_integer_arguments_cold() {
        use crate::kernel::{MachineOperandView, SharedPureApplication, WrittenWordSlot};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let arguments = vec![
            PureFunctionArgument::Value(ProgramValue::uint64_literal(17)),
            PureFunctionArgument::Integer(IntegerTerm::constant_i64(23).into()),
            PureFunctionArgument::Value(ProgramValue::int64_literal(29)),
            PureFunctionArgument::Value(ProgramValue::Bool(crate::kernel::RetainedBool::cast(
                MachineIntegerType::UInt8,
                &StoredConditionTerm::constant(true),
            ))),
        ];
        let name = "retained_alpha_call_slots";
        let retained = KernelTerm::written_mixed_call(
            format,
            name.into(),
            arguments.clone(),
            crate::kernel::DeclaredResultType::int32(),
        );
        let Some(WrittenWordSlot::MixedCall(call)) = retained.node().written_word_slot() else {
            panic!("retained mixed call");
        };

        let mut expected_work = fold_keys::bindings();
        let arguments_key = arguments
            .iter()
            .map(|argument| {
                alpha_pure_function_argument_key_with_bindings::<false>(
                    argument,
                    &mut expected_work,
                    &mut 0,
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let mut written = fold_keys::bindings();
        let key =
            alpha_machine_key::<false>(MachineOperandView::Shared(&retained), &mut written, &mut 0)
                .unwrap();
        let AlphaMachineNode::MixedCall(callee, edges) = &key.nodes[key.root] else {
            panic!("mixed call key")
        };
        assert_eq!(callee, name);
        assert_eq!(
            edges,
            &[
                AlphaCallArgument::Scalar(ProgramType::UInt64, 0),
                AlphaCallArgument::Other(Box::new(arguments_key[1].clone())),
                AlphaCallArgument::Scalar(ProgramType::Int64, 1),
                AlphaCallArgument::Scalar(ProgramType::Bool, 2),
            ]
        );
        // The operand node and the mixed call each debit one additional unit.
        assert_eq!(written.work_units, expected_work.work_units + 2);
        assert!(!call.has_native_output());
        assert!(call.parts().1.iter().all(|slot| match slot {
            crate::kernel::ApplicationSlot::Scalar { output, .. } => output.get().is_none(),
            crate::kernel::ApplicationSlot::Input(_) => true,
        }));

        let PureFunctionArgument::Value(ProgramValue::Bool(boolean)) = &arguments[3] else {
            unreachable!()
        };
        assert!(!boolean.has_compatibility_word());
        let application = SharedPureApplication::intern(name.into(), arguments);
        assert_eq!(
            alpha_application_count_key::<false>(&application, &mut fold_keys::bindings(), &mut 0),
            Some(AlphaBitvectorKey::PureApplicationCount {
                name: name.into(),
                arguments: arguments_key.clone(),
            })
        );
        assert_eq!(
            alpha_boolean_application_key::<false>(
                &application,
                &mut fold_keys::bindings(),
                &mut 0
            ),
            Some(AlphaConditionKey::BoolApplication {
                name: name.into(),
                arguments: arguments_key,
            })
        );
        assert!(!application.has_written_scalar_argument_output(0));
        assert!(!application.has_written_scalar_argument_output(2));
        assert!(!application.has_native_call_output());
    }

    #[test]
    fn compound_alpha_keys_preserve_cast_spelling_and_both_written_arms() {
        use crate::kernel::{MachineCastSpelling, MachineOperandView};
        use MachineIntegerType::{Int32, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let binder = Variable(1_029_532);
        let mut scope = fold_keys::bindings();
        scope.bitvector.insert(binder, 2);
        let mut key = |root: &KernelTerm| {
            let key =
                alpha_machine_key::<false>(MachineOperandView::Shared(root), &mut scope, &mut 3)
                    .unwrap();
            assert!(!root.written_compound_has_native_output());
            key
        };
        let cast = KernelTerm::fixture_written_cast(Int32, UInt64, int32_var(binder));
        let bound = AlphaMachineNode::Leaf(AlphaBitvectorKey::Variable(AlphaVariableKey::Bound(2)));
        assert_eq!(
            key(&cast).nodes,
            vec![
                bound.clone(),
                AlphaMachineNode::Cast(MachineCastSpelling::Generic as u8, Int32, UInt64, 0),
            ]
        );
        let choice = KernelTerm::fixture_written_choice(
            Int32,
            StoredConditionTerm::constant(false),
            [int32_var(binder), int32_literal(17)],
        );
        assert_eq!(
            key(&choice).nodes,
            vec![
                bound,
                AlphaMachineNode::Leaf(AlphaBitvectorKey::Constant(17)),
                AlphaMachineNode::If(Box::new(AlphaConditionKey::Constant(false)), [0, 1]),
            ]
        );
    }

    #[test]
    fn retained_read_alpha_keys_preserve_selection_budget_and_refusal() {
        use crate::kernel::{MachineOperandView, ProgramPoint};

        /// `retained` keys as the `reference` root of the same read does.
        fn compare<const ALLOW_LOADS: bool>(
            reference: &KernelTerm,
            retained: &KernelTerm,
            state_aware: bool,
            admitted: bool,
        ) {
            let mut old = fold_keys::bindings();
            old.state_aware = state_aware;
            let mut shared = fold_keys::bindings();
            shared.state_aware = state_aware;

            let expected = alpha_machine_key::<ALLOW_LOADS>(
                MachineOperandView::Shared(reference),
                &mut old,
                &mut 0,
            );
            assert_eq!(expected.is_some(), admitted);
            let actual = alpha_machine_key::<ALLOW_LOADS>(
                MachineOperandView::Shared(retained),
                &mut shared,
                &mut 0,
            );
            assert_eq!(actual, expected);
            assert_eq!(shared.work_units, old.work_units);
            assert_eq!(shared.raw_state_load_seen, old.raw_state_load_seen);
            assert!(!retained.has_cached_machine_leaf());
        }

        let _session = crate::kernel::VerificationSession::enter();
        let block = "retained-read-alpha-key";
        let memory = SymbolicMemory::new().with_block(block, 16);
        let detached = ProgramPoint::at(&crate::kernel::intern_memory(memory.clone()));
        let exact = ProgramPoint::starting_at(&memory).for_exact_read();
        let pointer = Address::new(block.into(), AddressOffset::variable(Variable(1_029_528)));
        for point in [detached, exact] {
            let read = crate::kernel::WrittenMachineRead::named(
                point.clone(),
                Box::new(pointer.clone()),
                LoadKind::Bits64,
            );
            let word = KernelTerm::from_written_word_slot(
                MachineIntegerType::Int64,
                crate::kernel::WrittenWordSlot::Read(read.clone(), Default::default()),
            );
            let held = KernelTerm::from_owned_machine_read(MachineIntegerType::Int64, read);
            // An owned Int64 read is its typed descriptor.
            assert!(matches!(
                held.integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ));
            compare::<false>(&word, &held, false, false);
            compare::<true>(&word, &held, false, true);
            compare::<false>(&word, &held, true, true);
            let Some(crate::kernel::WrittenWordSlot::Read(_, output)) =
                word.node().written_word_slot()
            else {
                panic!("selected read slot")
            };
            assert!(output.get().is_none());
            assert_eq!(
                memory_operands::operand(MachineOperandView::Shared(&held)),
                memory_operands::operand(MachineOperandView::Shared(&word)),
            );
            assert!(!held.has_cached_machine_leaf());
        }

        let retained =
            KernelTerm::rewritten_integer_address(MachineIntegerType::Int64, &pointer, None);
        for state_aware in [false, true] {
            let mut bindings = AlphaBindings {
                state_aware,
                ..fold_keys::bindings()
            };
            let key = alpha_machine_key::<false>(
                MachineOperandView::Shared(&retained),
                &mut bindings,
                &mut 0,
            )
            .unwrap();
            let address =
                alpha_pointer_key_with_bindings::<false>(&pointer, &mut bindings, &mut 0).unwrap();
            assert_eq!(
                key.nodes,
                vec![AlphaMachineNode::Leaf(AlphaBitvectorKey::Address(
                    Box::new(address)
                ))]
            );
            assert!(!bindings.raw_state_load_seen);
        }
        assert!(!retained.has_cached_machine_leaf());
    }

    fn int32_index() -> IntegerRangeFoldIndex {
        IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::from_shared(int32_literal(0)).unwrap(),
            end: SharedIntegerRangeEndpoint::from_shared(int32_literal(2)).unwrap(),
        }
    }

    fn fold_body(memory: &SharedMemory, item: Variable) -> IntegerTerm {
        IntegerTerm::Machine(shared_machine(
            MachineIntegerType::Int32,
            read_word(
                crate::kernel::ProgramPoint::at(memory),
                Box::new(Address::new(
                    "retained_state-alpha".into(),
                    AddressOffset::variable(item),
                )),
                crate::kernel::LoadKind::Int32,
            ),
        ))
    }

    fn fold(memory: &SharedMemory, accumulator: Variable, item: Variable) -> IntegerTerm {
        IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            fold_body(memory, item),
        )
    }

    fn registered_load_interner_stats() -> (usize, usize) {
        ALPHA_REGISTERED_LOAD_INTERNER.with(|cell| {
            let Some(interner) = cell.borrow().upgrade() else {
                return (0, 0);
            };
            let Ok(interner) = interner.lock() else {
                return (0, 0);
            };
            let entries = interner.buckets.values().map(Vec::len).sum();
            let live = interner
                .buckets
                .values()
                .flat_map(|bucket| bucket.iter())
                .filter(|candidate| candidate.strong_count() != 0)
                .count();
            (entries, live)
        })
    }

    fn registered_load_interner_live_states() -> BTreeSet<(u32, u32)> {
        ALPHA_REGISTERED_LOAD_INTERNER.with(|cell| {
            let Some(interner) = cell.borrow().upgrade() else {
                return BTreeSet::new();
            };
            let Ok(interner) = interner.lock() else {
                return BTreeSet::new();
            };
            interner
                .buckets
                .values()
                .flat_map(|bucket| bucket.iter())
                .filter_map(|candidate| candidate.upgrade())
                .map(|record| record.retained_state._state.arena_id())
                .collect()
        })
    }

    fn equality(term: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(IntegerTerm::constant_i64(9).into(), term.into()),
            true,
        )
    }

    #[test]
    fn state_alpha_explicit_and_registered_loads_share_nested_identity() {
        let block = "retained_state-alpha-equivalent-loads";
        let point =
            crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new().with_block(block, 64));
        let first_pointer = Address::new(block.into(), AddressOffset::constant(0));
        let first_load = crate::kernel::load_variable_for_cell_with_origin(
            &point,
            &first_pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &point,
        );
        let nested_pointer = Address::new(block.into(), AddressOffset::variable(first_load));
        let nested_load = crate::kernel::load_variable_for_cell_with_origin(
            &point,
            &nested_pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &point,
        );
        // Rebuild each explicit read at precisely the point its variable names.
        let (first_point, first_registered_pointer) =
            crate::kernel::eval::registered_load_point_for_variable(&first_load)
                .expect("first load should have a registry entry");
        let (nested_point, nested_registered_pointer) =
            crate::kernel::eval::registered_load_point_for_variable(&nested_load)
                .expect("nested load should have a registry entry");
        let fold_with_body = |body: KernelTerm| {
            IntegerTerm::range_fold(
                int32_index(),
                IntegerTerm::constant_i64(0),
                Variable(313_100),
                Variable(313_101),
                IntegerTerm::Machine(shared_machine(MachineIntegerType::Int32, body)),
            )
        };
        let explicit_first: SharedIntegerTerm = fold_with_body(read_word(
            first_point,
            Box::new(first_registered_pointer),
            crate::kernel::LoadKind::Int32,
        ))
        .into();
        let registered_first: SharedIntegerTerm = fold_with_body(int32_var(first_load)).into();
        let explicit_nested: SharedIntegerTerm = fold_with_body(read_word(
            nested_point,
            Box::new(nested_registered_pointer),
            crate::kernel::LoadKind::Int32,
        ))
        .into();
        let registered_nested: SharedIntegerTerm = fold_with_body(int32_var(nested_load)).into();

        assert_eq!(
            integer_fold_alpha_key(&explicit_first),
            integer_fold_alpha_key(&registered_first)
        );
        assert_eq!(
            integer_fold_alpha_key(&explicit_nested),
            integer_fold_alpha_key(&registered_nested)
        );
        assert_eq!(
            integer_equality_alpha_key(&equality(explicit_nested.as_ref().clone())),
            integer_equality_alpha_key(&equality(registered_nested.as_ref().clone()))
        );
    }

    #[test]
    fn state_alpha_fold_loads_require_exact_state_identity() {
        let pointer = Address::new("retained_state-alpha".into(), AddressOffset::constant(0));
        let before = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("retained_state-alpha", 8),
        );
        let after = crate::kernel::intern_memory(
            before
                .as_ref()
                .clone()
                .store(pointer, crate::kernel::test_terms::int32_literal_value(7)),
        );

        let source = integer_equality_alpha_key(&equality(fold(
            &before,
            Variable(310_000),
            Variable(310_001),
        )))
        .expect("explicit load fold should have an exact alpha key");
        let renamed = integer_equality_alpha_key(&equality(fold(
            &before,
            Variable(311_000),
            Variable(311_001),
        )))
        .expect("renamed explicit load fold should have an exact alpha key");
        let changed_memory_state = integer_equality_alpha_key(&equality(fold(
            &after,
            Variable(311_000),
            Variable(311_001),
        )))
        .expect("changed-state fold should still have a key");

        assert_eq!(source, renamed);
        assert_ne!(source, changed_memory_state);
    }

    #[test]
    fn state_alpha_rejects_unknown_registered_loads() {
        let unknown_load = Variable((1 << 40) + 313);
        let memory = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("retained_state-alpha", 8),
        );
        let term = IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            Variable(312_000),
            Variable(312_001),
            IntegerTerm::Machine(shared_machine(
                MachineIntegerType::Int32,
                read_word(
                    crate::kernel::ProgramPoint::at(&memory),
                    Box::new(Address::new(
                        "retained_state-alpha".into(),
                        AddressOffset::variable(unknown_load),
                    )),
                    crate::kernel::LoadKind::Int32,
                ),
            )),
        );

        assert!(integer_equality_alpha_key(&equality(term)).is_none());
    }

    #[test]
    fn state_alpha_registered_loads_keep_their_state_identity() {
        let pointer = Address::new("retained_state-alpha".into(), AddressOffset::constant(0));
        let before = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("retained_state-alpha", 8),
        );
        let after = crate::kernel::intern_memory(before.as_ref().clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(11),
        ));
        let before_load = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(before.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(before.memory()),
        );
        let after_load = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(after.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(after.memory()),
        );

        let make = |load: Variable, accumulator: Variable, item: Variable| {
            IntegerTerm::range_fold(
                int32_index(),
                IntegerTerm::constant_i64(0),
                accumulator,
                item,
                IntegerTerm::Machine(shared_machine(MachineIntegerType::Int32, int32_var(load))),
            )
        };
        let before_key = integer_equality_alpha_key(&equality(make(
            before_load,
            Variable(313_000),
            Variable(313_001),
        )))
        .expect("registered load should resolve to an exact key");
        let renamed_before_key = integer_equality_alpha_key(&equality(make(
            before_load,
            Variable(314_000),
            Variable(314_001),
        )))
        .expect("renamed registered load should resolve to an exact key");
        let after_key = integer_equality_alpha_key(&equality(make(
            after_load,
            Variable(314_000),
            Variable(314_001),
        )))
        .expect("registered load from another state should resolve to an exact key");

        assert_eq!(before_key, renamed_before_key);
        assert_ne!(before_key, after_key);
    }

    /// A pointer loaded from memory is its own block, named by its load
    /// variable, so `forall k { p[k] == 1 }` for a loaded `p` reads a cell
    /// whose block is a load. Renaming `k` renames the address inside the
    /// cell's load, and the key must follow it there as it does at an
    /// offset position; the load naming the block keeps its identity.
    #[test]
    fn state_alpha_renames_a_binder_under_a_loaded_address_base() {
        let block = "loaded-address-base-alpha";
        let point =
            crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new().with_block(block, 16));
        let field = |offset: i64| Address::new(block.into(), AddressOffset::constant(offset));
        let loaded = crate::kernel::load_variable_for_cell_with_origin(
            &point,
            &field(0),
            crate::kernel::LoadKind::Int32,
            8,
            &point,
        );
        let other = crate::kernel::load_variable_for_cell_with_origin(
            &point,
            &field(8),
            crate::kernel::LoadKind::Int32,
            8,
            &point,
        );
        let every_element_is_one = |base: Variable, binder: Variable| {
            let element = Address::new(
                AddressBase::Symbolic(base),
                scale_int32(int32_var(binder), 4),
            );
            let element_load = crate::kernel::load_variable_for_cell_with_origin(
                &point,
                &element,
                crate::kernel::LoadKind::Int32,
                4,
                &point,
            );
            crate::kernel::quantifiers::test_forall(
                Default::default(),
                binder,
                Sort::ProgramInt32,
                Proposition::condition_is(
                    root_condition::written_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [&int32_var(element_load), &int32_literal(1)],
                    ),
                    true,
                ),
            )
        };

        let key = proposition_identity_key(&every_element_is_one(loaded, Variable(315_000)))
            .expect("a loaded address base should resolve to an exact key");
        let renamed = proposition_identity_key(&every_element_is_one(loaded, Variable(315_001)))
            .expect("a renamed binder should resolve to an exact key");
        let other_base = proposition_identity_key(&every_element_is_one(other, Variable(315_001)))
            .expect("another loaded pointer should resolve to an exact key");

        assert_eq!(key, renamed);
        assert_ne!(key, other_base);
    }

    #[test]
    fn state_alpha_accepts_free_program_endpoints_and_body_values() {
        let start = Variable(319_000);
        let end = Variable(319_001);
        let payload = Variable(319_002);
        let make = |accumulator: Variable, item: Variable| {
            IntegerTerm::range_fold(
                IntegerRangeFoldIndex::Int32 {
                    start: SharedIntegerRangeEndpoint::from_shared(int32_var(start)).unwrap(),
                    end: SharedIntegerRangeEndpoint::from_shared(int32_var(end)).unwrap(),
                },
                IntegerTerm::constant_i64(0),
                accumulator,
                item,
                IntegerTerm::Machine(shared_machine(
                    MachineIntegerType::Int32,
                    int32_var(payload),
                )),
            )
        };
        let source: SharedIntegerTerm = make(Variable(319_010), Variable(319_011)).into();
        let renamed: SharedIntegerTerm = make(Variable(319_020), Variable(319_021)).into();

        assert!(integer_equality_alpha_key(&equality(source.as_ref().clone())).is_some());
        assert_eq!(
            integer_fold_alpha_key(&source),
            integer_fold_alpha_key(&renamed)
        );
        assert_eq!(
            integer_terms_alpha_equivalent(&source, &renamed),
            Some(true)
        );
    }

    #[test]
    fn state_alpha_fold_comparison_uses_exact_state_identity() {
        let pointer = Address::new("retained_state-alpha".into(), AddressOffset::constant(0));
        let before = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("retained_state-alpha", 8),
        );
        let after = crate::kernel::intern_memory(
            before
                .as_ref()
                .clone()
                .store(pointer, crate::kernel::test_terms::int32_literal_value(13)),
        );
        let make = |memory: &SharedMemory, accumulator: Variable, item: Variable| {
            let term = fold_body(memory, item);
            IntegerTerm::range_fold(
                int32_index(),
                IntegerTerm::constant_i64(0),
                accumulator,
                item,
                term,
            )
        };
        let before_term: SharedIntegerTerm =
            make(&before, Variable(320_000), Variable(320_001)).into();
        let renamed_term: SharedIntegerTerm =
            make(&before, Variable(320_100), Variable(320_101)).into();
        let after_term: SharedIntegerTerm =
            make(&after, Variable(320_100), Variable(320_101)).into();

        assert_eq!(
            integer_terms_alpha_equivalent(&before_term, &renamed_term),
            Some(true)
        );
        assert_eq!(
            integer_terms_alpha_equivalent(&before_term, &after_term),
            Some(false)
        );
    }

    #[test]
    fn state_alpha_nested_folds_canonicalize_load_pointers() {
        let pointer = Address::new("retained_state-alpha".into(), AddressOffset::constant(0));
        let before = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("retained_state-alpha", 8),
        );
        let after = crate::kernel::intern_memory(before.as_ref().clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(5),
        ));
        let nested = |memory: &SharedMemory, accumulator: Variable, item: Variable| {
            let inner = fold(memory, Variable(316_000), Variable(316_001));
            IntegerTerm::range_fold(
                int32_index(),
                IntegerTerm::constant_i64(0),
                accumulator,
                item,
                inner,
            )
        };
        let source = integer_equality_alpha_key(&equality(nested(
            &before,
            Variable(316_100),
            Variable(316_101),
        )))
        .expect("nested explicit load fold should have an exact alpha key");
        let renamed = integer_equality_alpha_key(&equality(nested(
            &before,
            Variable(317_100),
            Variable(317_101),
        )))
        .expect("renamed nested explicit load fold should have an exact alpha key");
        let changed_memory_state = integer_equality_alpha_key(&equality(nested(
            &after,
            Variable(317_100),
            Variable(317_101),
        )))
        .expect("changed nested state should still have a key");

        assert_eq!(source, renamed);
        assert_ne!(source, changed_memory_state);
    }

    fn registered_load_chain(depth: usize) -> (SharedMemory, Variable) {
        let block = format!("retained_state-alpha-registry-{depth}");
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block(block.clone(), 4096));
        let mut pointer = Address::new(block.into(), AddressOffset::constant(0));
        let mut load = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        );
        for _ in 0..depth {
            pointer = pointer.with_offset(AddressOffset::variable(load));
            load = crate::kernel::load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &pointer,
                crate::kernel::LoadKind::Int32,
                4,
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            );
        }
        (memory, load)
    }

    fn registered_load_branching_chain(depth: usize) -> (SharedMemory, Variable) {
        let block = format!("retained_state-alpha-registry-branch-{depth}");
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block(block.clone(), 4096));
        let mut pointer = Address::new(block.into(), AddressOffset::constant(0));
        let mut load = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        );
        for _ in 0..depth {
            pointer = pointer.with_offset(AddressOffset::raw_add(
                AddressOffset::variable(load),
                AddressOffset::variable(load),
            ));
            load = crate::kernel::load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &pointer,
                crate::kernel::LoadKind::Int32,
                4,
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            );
        }
        (memory, load)
    }

    #[test]
    fn state_alpha_registered_load_dags_stop_at_the_active_budget() {
        let (_, load) = registered_load_chain(128);
        let term = IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            Variable(322_000),
            Variable(322_001),
            IntegerTerm::Machine(shared_machine(MachineIntegerType::Int32, int32_var(load))),
        );
        let tactic = crate::instrumentation::TacticEvent {
            source_tactic_path: None,
            claim: "integer.state_alpha_budget".into(),
            tactic_index: 0,
            tactic_name: "state_alpha_budget".into(),
            class: "simple".into(),
            statement_index: 0,
            source_index: 0,
        };
        let limits = crate::instrumentation::TacticWorkLimits {
            simple: 16,
            smart: 16,
            control: 16,
        };
        let ((key, work), events) = crate::instrumentation::with_tactic_work_limits(limits, || {
            crate::instrumentation::collect(|| {
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticStarted(tactic.clone()),
                );
                let result = crate::instrumentation::measure_deterministic_work(|| {
                    integer_equality_alpha_key(&equality(term))
                });
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticFailed(tactic.clone()),
                );
                result
            })
        });
        assert!(key.is_none(), "budgeted state traversal must reject");
        assert!(
            work <= 32,
            "registry traversal exceeded bounded work: {work}"
        );
        assert!(events.iter().any(|event| matches!(
            event,
            crate::instrumentation::VerificationEvent::TacticWorkBudgetExceeded { .. }
        )));
    }

    #[test]
    fn state_alpha_drops_unreachable_registered_load_states() {
        let early_memory = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("retained_state-alpha-early", 8),
        );
        let early_term: SharedIntegerTerm =
            fold(&early_memory, Variable(324_000), Variable(324_001)).into();
        let early_key = integer_fold_alpha_key(&early_term).expect("early fold key");
        let early_identity = early_memory.arena_id();

        for index in 0..64u64 {
            let block = format!("retained_state-alpha-temporary-{index}");
            let memory =
                crate::kernel::intern_memory(SymbolicMemory::new().with_block(block.clone(), 8));
            let term: SharedIntegerTerm = IntegerTerm::range_fold(
                int32_index(),
                IntegerTerm::constant_i64(0),
                Variable(324_100 + index * 2),
                Variable(324_101 + index * 2),
                IntegerTerm::Machine(shared_machine(
                    MachineIntegerType::Int32,
                    read_word(
                        crate::kernel::ProgramPoint::at(&memory),
                        Box::new(Address::new(block.into(), AddressOffset::constant(0))),
                        crate::kernel::LoadKind::Int32,
                    ),
                )),
            )
            .into();
            let _temporary_key = integer_fold_alpha_key(&term).expect("temporary fold key");
        }

        let (entries, live) = registered_load_interner_stats();
        assert!(
            entries <= 16,
            "weak registry entries were not cleaned: {entries}"
        );
        assert_eq!(live, 1, "only the retained early load should stay live");
        assert!(registered_load_interner_live_states().contains(&early_identity));
        drop(early_key);

        let mut trigger_key = None;
        for index in 0..16u64 {
            let block = format!("retained_state-alpha-cleanup-trigger-{index}");
            let memory =
                crate::kernel::intern_memory(SymbolicMemory::new().with_block(block.clone(), 8));
            let term: SharedIntegerTerm = IntegerTerm::range_fold(
                int32_index(),
                IntegerTerm::constant_i64(0),
                Variable(325_000 + index * 2),
                Variable(325_001 + index * 2),
                IntegerTerm::Machine(shared_machine(
                    MachineIntegerType::Int32,
                    read_word(
                        crate::kernel::ProgramPoint::at(&memory),
                        Box::new(Address::new(block.into(), AddressOffset::constant(0))),
                        crate::kernel::LoadKind::Int32,
                    ),
                )),
            )
            .into();
            trigger_key = Some(integer_fold_alpha_key(&term).expect("cleanup trigger key"));
        }
        assert!(!registered_load_interner_live_states().contains(&early_identity));
        drop(trigger_key);
        assert_eq!(registered_load_interner_stats(), (0, 0));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/fact_keys/memory_state_alpha_tests.rs");
    }
}

#[cfg(test)]
#[test]
fn count_alpha_keys_use_ordered_arguments_in_the_enclosing_binder_scope() {
    use crate::kernel::{
        KernelTermExport, MachineOperandView, SharedPureApplication, VerificationSession,
    };

    let _session = VerificationSession::enter();
    let key = |name: &str, outer: Variable, free: Variable, swap: bool| {
        let word = |variable| {
            PureFunctionArgument::Value(ProgramValue::UInt32(
                crate::kernel::test_terms::retained_uint32(crate::kernel::test_terms::uint32_var(
                    variable,
                )),
            ))
        };
        let mut arguments = vec![
            word(outer),
            PureFunctionArgument::Integer(IntegerTerm::Variable(outer).into()),
            word(free),
        ];
        if swap {
            arguments.swap(0, 2);
        }
        let call = SharedPureApplication::intern(name.to_owned(), arguments);
        let count = KernelTerm::application_count(&call);
        let mut bindings = fold_keys::bindings();
        bindings.bitvector.insert(outer, 0);
        bindings.integer.insert(outer, 1);
        let before = KernelTermExport::machine_export_count();
        let typed_key =
            alpha_machine_key::<false>(MachineOperandView::Shared(&count), &mut bindings, &mut 2)
                .unwrap();
        assert_eq!(KernelTermExport::machine_export_count(), before);
        typed_key
    };
    let free = Variable(83008);
    let original = key("rows", Variable(83001), free, false);
    assert_eq!(original, key("rows", Variable(83002), free, false));
    assert_ne!(original, key("rows", Variable(83001), free, true));
    assert_ne!(original, key("cols", Variable(83001), free, false));
    assert_ne!(
        original,
        key("rows", Variable(83001), Variable(83009), false)
    );
}

#[cfg(test)]
mod machine_quantifier_identity_tests {
    use super::*;

    #[test]
    fn quantified_machine_comparisons_share_native_and_integer_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            use IntegerComparisonOperator as Op;
            for (relation, operator) in [
                (CompareRelation::Equal, Op::Equal),
                (CompareRelation::LessThan, Op::LessThan),
                (CompareRelation::LessEqual, Op::LessEqual),
                (CompareRelation::GreaterThan, Op::GreaterThan),
                (CompareRelation::GreaterEqual, Op::GreaterEqual),
            ] {
                for truth in [false, true] {
                    use crate::kernel::test_terms::{integer_observation, machine_variable};
                    let [x, y] = [981, 982].map(|id| machine_variable(format, Variable(id)));
                    let native = crate::kernel::test_terms::root_condition::written_comparison(
                        format,
                        relation,
                        [&x, &y],
                    );
                    let left = integer_observation(format, x.clone()).unwrap().into();
                    let right = integer_observation(format, y.clone()).unwrap().into();
                    let shared = operator.written(left, right);
                    let stored = crate::kernel::StoredConditionTerm::written_machine_comparison(
                        format,
                        relation,
                        [&x, &y].map(crate::kernel::MachineOperandView::Shared),
                    );
                    let native = native;
                    let quantified = |condition, truth| {
                        crate::kernel::quantifiers::test_forall(
                            crate::kernel::BinderName::written("i"),
                            Variable(981),
                            Sort::ProgramInteger(format),
                            Proposition::condition_is(condition, truth),
                        )
                    };
                    assert!(
                        propositions_are_alpha_equal(
                            &quantified(native.clone(), truth),
                            &quantified(shared.clone(), truth)
                        ),
                        "{format:?} {relation:?} {truth}"
                    );
                    assert!(propositions_are_alpha_equal(
                        &quantified(native.clone(), truth),
                        &quantified(stored.clone(), truth)
                    ));

                    assert!(
                        !propositions_are_alpha_equal(
                            &quantified(native, !truth),
                            &quantified(shared, truth)
                        ),
                        "opposite polarity"
                    );
                }
            }
        }
    }

    /// A word comparison over arithmetic keys its operands as views: it is
    /// alpha-equal to its Integer reading and to itself under a renamed
    /// binder, and differs from the comparison of a different sum.
    #[test]
    fn quantified_word_comparisons_over_arithmetic_share_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{
            binary, int32_literal, integer_observation, machine_variable, uint32_literal,
        };
        use IntegerComparisonOperator as Op;
        for (format, one) in [
            (MachineIntegerType::Int32, int32_literal(1)),
            (MachineIntegerType::UInt32, uint32_literal(1)),
        ] {
            let var = |variable| machine_variable(format, Variable(variable));
            let sum = |variable, addend: &KernelTerm| {
                binary(
                    format,
                    crate::kernel::MachineBinaryOp::Add,
                    var(variable),
                    addend.clone(),
                )
            };
            for (relation, operator) in [
                (CompareRelation::Equal, Op::Equal),
                (CompareRelation::LessThan, Op::LessThan),
                (CompareRelation::GreaterEqual, Op::GreaterEqual),
            ] {
                let native = |variable, addend: &KernelTerm| {
                    crate::kernel::test_terms::root_condition::written_comparison(
                        format,
                        relation,
                        [&sum(variable, addend), &var(984)],
                    )
                };
                let integer = operator.written(
                    integer_observation(format, sum(981, &one)).unwrap().into(),
                    integer_observation(format, var(984)).unwrap().into(),
                );
                let quantified = |variable, condition| {
                    crate::kernel::quantifiers::test_forall(
                        crate::kernel::BinderName::written("i"),
                        Variable(variable),
                        Sort::ProgramInteger(format),
                        Proposition::condition_is(condition, true),
                    )
                };
                let fact = quantified(981, native(981, &one));
                assert!(
                    propositions_are_alpha_equal(&fact, &quantified(981, integer)),
                    "{format:?} {relation:?} Integer reading"
                );
                assert!(
                    propositions_are_alpha_equal(&fact, &quantified(983, native(983, &one))),
                    "{format:?} {relation:?} renamed binder"
                );
                assert!(
                    !propositions_are_alpha_equal(
                        &fact,
                        &quantified(981, native(981, &sum(985, &one)))
                    ),
                    "{format:?} {relation:?} different sum"
                );
            }
        }
    }

    #[test]
    fn wide_quantified_keys_rename_binders_without_erasing_width_or_high_bits() {
        let quantified = |variable, wide, bound| {
            crate::kernel::quantifiers::test_exists(
                "x".into(),
                Variable(variable),
                Sort::ProgramInt64,
                Proposition::condition_is(
                    if wide {
                        crate::kernel::test_terms::root_condition::written_comparison(
                            MachineIntegerType::Int64,
                            CompareRelation::Equal,
                            [
                                &crate::kernel::test_terms::int64_var(Variable(variable)),
                                &crate::kernel::test_terms::int64_literal(bound),
                            ],
                        )
                    } else {
                        crate::kernel::test_terms::root_condition::written_comparison(
                            MachineIntegerType::Int32,
                            CompareRelation::Equal,
                            [
                                &crate::kernel::test_terms::int32_var(Variable(variable)),
                                &crate::kernel::test_terms::int32_literal(bound as u32),
                            ],
                        )
                    },
                    true,
                ),
            )
        };
        let wide = quantified(1, true, 1i64 << 32);
        let renamed = quantified(2, true, 1i64 << 32);
        assert!(quantified_equivalence_index_key(&wide).is_some());
        assert!(propositions_are_alpha_equal(&wide, &renamed));
        assert!(!propositions_are_alpha_equal(
            &wide,
            &quantified(2, true, 0)
        ));
        assert!(!propositions_are_alpha_equal(
            &wide,
            &quantified(2, false, 1i64 << 32)
        ));
        let mut unsigned = renamed;
        let Proposition::Exists { sort, .. } = &mut unsigned else {
            unreachable!()
        };
        *sort = Sort::ProgramInteger(MachineIntegerType::UInt64);
        assert!(!propositions_are_alpha_equal(&wide, &unsigned));
    }
}

#[cfg(test)]
mod pointer_index_tests;

#[cfg(test)]
fn assert_stored_proposition_keys(
    root: &crate::kernel::KernelTerm,
    expected: &MemoryErasedConditionKey,
) {
    let condition = crate::kernel::StoredConditionTerm::from_root(root.clone()).unwrap();
    for truth in [true, false] {
        let goal = Proposition::ConditionIs(condition.clone(), truth);
        assert_eq!(
            memory_erased_proposition_key(&goal),
            MemoryErasedPropositionKey::Condition(expected.clone(), truth),
        );
    }
}

#[cfg(test)]
mod boolean_atom_tests {
    use super::*;
    use crate::kernel::StoredConditionTerm;
    use std::collections::hash_map::DefaultHasher;

    #[test]
    fn alpha_keys_read_boolean_connectives_without_exporting_the_call() {
        let _session = crate::kernel::VerificationSession::enter();
        let call =
            KernelTerm::checked_call(crate::kernel::KernelType::Bool, "alpha_call".into(), vec![]);
        let negation = KernelTerm::boolean_if_raw([
            call.clone(),
            KernelTerm::boolean_literal(false),
            KernelTerm::boolean_literal(true),
        ]);
        let equation = KernelTerm::boolean_equal_raw([call.clone(), negation.clone()]);
        let call_key = || {
            Box::new(AlphaConditionKey::BoolApplication {
                name: "alpha_call".into(),
                arguments: vec![],
            })
        };
        let expected = AlphaConditionKey::BoolEqual(
            call_key(),
            Box::new(AlphaConditionKey::BoolIf(
                call_key(),
                Box::new(AlphaConditionKey::Constant(false)),
                Box::new(AlphaConditionKey::Constant(true)),
            )),
        );
        for truth in [true, false] {
            let fact = Proposition::ConditionIs(
                StoredConditionTerm::from_root(equation.clone()).unwrap(),
                truth,
            );
            assert_eq!(
                alpha_proposition_key::<false>(&fact, &mut BTreeMap::new(), &mut 0),
                Some(AlphaPropositionKey::Condition(expected.clone(), truth))
            );
        }
    }

    #[test]
    fn stored_boolean_atoms_keep_written_hash_order_and_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let atoms = [
            crate::kernel::StoredConditionTerm::constant(false),
            crate::kernel::StoredConditionTerm::constant(true),
        ];
        let stored = atoms
            .each_ref()
            .map(|atom| StoredConditionTerm::from_root(atom.root().unwrap().clone()).unwrap());
        for ((atom, term), value) in atoms.iter().zip(&stored).zip([false, true]) {
            let mut written_hash = DefaultHasher::new();
            let mut stored_hash = DefaultHasher::new();
            atom.hash(&mut written_hash);
            term.hash(&mut stored_hash);
            assert_eq!(written_hash.finish(), stored_hash.finish());
            for (other_atom, other_term) in atoms.iter().zip(&stored) {
                assert_eq!(atom.cmp(other_atom), term.cmp(other_term));
            }
            assert_stored_proposition_keys(
                term.root().unwrap(),
                &MemoryErasedConditionKey::Constant(value),
            );
        }
        let variables = [Variable(998651), Variable(998652)];
        let binders = variables.map(StoredConditionTerm::variable);
        assert!(stored[1] < binders[0] && binders[0] < binders[1]);
        for (binder, variable) in binders.iter().zip(variables) {
            assert_stored_proposition_keys(
                binder.root().unwrap(),
                &MemoryErasedConditionKey::Variable(variable),
            );
        }
    }
}

#[cfg(test)]
mod algebraic_condition_tests {
    use super::*;
    use crate::kernel::{KernelMatch, StoredConditionTerm};
    use std::collections::hash_map::DefaultHasher;

    #[test]
    fn algebraic_equality_keys_preserve_written_operands_and_order() {
        let _session = crate::kernel::VerificationSession::enter();
        let left = KernelMatch::test_scrutinee(vec![]);
        let mut right = left.clone();
        right.node = AlgebraicTermNode::Variable(Variable(998653));
        let forward = crate::kernel::StoredConditionTerm::algebraic_equal(&left, &right);
        let reversed = crate::kernel::StoredConditionTerm::algebraic_equal(&right, &left);
        let stored =
            [(&forward, &left, &right), (&reversed, &right, &left)].map(|(source, a, b)| {
                let root = source.kernel_operand();
                let term = StoredConditionTerm::from_root(root.clone()).unwrap();
                let mut written_hash = DefaultHasher::new();
                let mut stored_hash = DefaultHasher::new();
                source.hash(&mut written_hash);
                term.hash(&mut stored_hash);
                assert_eq!(written_hash.finish(), stored_hash.finish());
                assert_stored_proposition_keys(
                    &root,
                    &MemoryErasedConditionKey::AlgebraicEqual(
                        Box::new(a.clone()),
                        Box::new(b.clone()),
                    ),
                );
                term
            });
        assert_ne!(forward, reversed);
        assert_eq!(stored[0].cmp(&stored[1]), forward.cmp(&reversed));
    }
}

#[cfg(test)]
mod offset_condition_tests {
    use super::*;
    #[test]
    fn common_offset_condition_keys_match_native_and_retain_scale_and_signedness() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut keys = Vec::new();
        for width in [1, 8] {
            for unsigned in [false, true] {
                let source = StoredConditionTerm::written_offset_equal(
                    &AddressOffset::raw_add(
                        AddressOffset::constant(0),
                        crate::kernel::test_terms::scaled_int64_node(
                            crate::kernel::test_terms::int64_var(Variable(998600)),
                            width,
                            unsigned,
                        ),
                    ),
                    &AddressOffset::constant(0),
                );
                let root = crate::kernel::KernelTermImport::default().stored_condition(&source);
                let expected = memory_erased_condition_key(&source);
                let actual = memory_erased_boolean_operand_key(
                    crate::kernel::BooleanOperandView::Shared(&root),
                );
                assert_eq!(actual, expected);
                assert_stored_proposition_keys(&root, &actual);
                assert!(!keys.contains(&actual));
                keys.push(actual);
            }
        }
    }
}

#[cfg(test)]
mod raw_pointer_condition_tests {
    use super::*;
    #[test]
    fn raw_pointer_condition_keys_match_native_and_keep_block_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut keys = Vec::new();
        for block in [
            AddressBase::Symbolic(Variable(998610)),
            AddressBase::ExternalObject(Variable(998610)),
            AddressBase::FunctionSymbolic(Variable(998610)),
        ] {
            let source = StoredConditionTerm::written_address_equal(
                &Address::new(
                    block,
                    crate::kernel::test_terms::scaled_int64_node(
                        crate::kernel::test_terms::int64_var(Variable(998611)),
                        8,
                        true,
                    ),
                ),
                &Address::null(),
            );
            let root = crate::kernel::KernelTermImport::default().stored_condition(&source);
            let actual =
                memory_erased_boolean_operand_key(crate::kernel::BooleanOperandView::Shared(&root));
            assert_eq!(actual, memory_erased_condition_key(&source));
            assert_stored_proposition_keys(&root, &actual);
            assert!(!keys.contains(&actual));
            keys.push(actual);
        }
    }
}

#[cfg(test)]
mod complete_pointer_condition_tests {
    use super::*;
    use crate::kernel::SubobjectBounds;
    #[test]
    fn complete_pointer_conditions_keep_state_domain_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let a = Pointer::new(
            Address::symbolic(Variable(998620)),
            ProgramType::Int32Pointer,
        );
        let mut keys = Vec::new();
        for value in [
            a.clone(),
            a.clone().with_root_bounds(),
            a.clone().with_bounds(Some(SubobjectBounds::new(
                Address::null(),
                &crate::kernel::test_terms::int32_literal(4),
            ))),
        ] {
            let source = StoredConditionTerm::written_pointer_equal(&value, &a.clone());
            let root = crate::kernel::KernelTermImport::default().stored_condition(&source);
            let actual =
                memory_erased_boolean_operand_key(crate::kernel::BooleanOperandView::Shared(&root));
            assert_eq!(actual, memory_erased_condition_key(&source));
            assert_stored_proposition_keys(&root, &actual);
            assert!(!keys.contains(&actual));
            keys.push(actual);
        }
    }
}

#[cfg(test)]
mod machine_condition_tests {
    use super::*;
    #[test]
    fn stored_comparisons_keep_native_fact_identity_across_formats() {
        let _session = crate::kernel::VerificationSession::enter();
        use CompareRelation::*;
        for format in crate::kernel::machine_integer::FORMATS {
            for relation in [Equal, LessThan, LessEqual, GreaterThan, GreaterEqual] {
                use crate::kernel::test_terms as t;
                let variable = t::machine_variable(format, Variable(998632));
                let literal = t::machine_literal(format, 1);
                let source =
                    t::root_condition::written_comparison(format, relation, [&variable, &literal]);
                let identity = if format == MachineIntegerType::UInt32 && relation == Equal {
                    MachineIntegerType::Int32
                } else {
                    format
                };
                let expected = MemoryErasedConditionKey::Comparison(
                    BitvectorComparisonOp::Compare(identity, relation),
                    memory_operands::operand(t::view(&variable)),
                    memory_operands::operand(t::view(&t::machine_literal(identity, 1))),
                );
                assert_stored_proposition_keys(source.root().unwrap(), &expected);
            }
        }
    }

    #[test]
    fn overflow_conditions_keep_exact_format_and_operation_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut keys = Vec::new();
        for format in crate::kernel::machine_integer::FORMATS {
            for op in [
                crate::kernel::OverflowOperation::Add,
                crate::kernel::OverflowOperation::Subtract,
                crate::kernel::OverflowOperation::Multiply,
                crate::kernel::OverflowOperation::Divide,
                crate::kernel::OverflowOperation::ShiftLeft,
            ] {
                use crate::kernel::{MachineOperandView, StoredConditionTerm};
                let words = [998630, 998631]
                    .map(|id| crate::kernel::test_terms::machine_variable(format, Variable(id)));
                let stored = StoredConditionTerm::written_overflow(
                    format,
                    op,
                    words.each_ref().map(MachineOperandView::Shared),
                );
                let [left, right] = words
                    .each_ref()
                    .map(|word| memory_operands::operand(MachineOperandView::Shared(word)));
                let expected = MemoryErasedConditionKey::Comparison(
                    BitvectorComparisonOp::Overflows(format, op),
                    left,
                    right,
                );
                let actual = memory_erased_boolean_operand_key(stored.producer_view());
                assert_eq!(actual, expected);
                assert_stored_proposition_keys(stored.root().unwrap(), &expected);
                let [positive, negative] = [true, false].map(|truth| {
                    proposition_identity_key(&Proposition::condition_is(stored.clone(), truth))
                        .expect("written overflow identity")
                });
                assert_ne!(positive, negative);
                assert!(!keys.contains(&actual));
                keys.push(actual);
            }
        }
    }
}
