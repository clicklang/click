//! Condition indexes retain the admitted producer and order their
//! keys by the same written syntax used by native queries and fingerprints.
use super::*;
use crate::kernel::fact_collections::FactMap;
use std::cmp::Ordering;

#[derive(Clone, Debug)]
pub(in crate::kernel) struct WrittenConditionKey(pub(in crate::kernel) StoredConditionTerm);

#[derive(Clone, Copy)]
enum WrittenFactKey<'a> {
    Atomic(ConditionIdentity<'a>),
    Connective(BooleanOperandView<'a>),
}

impl<'a> WrittenFactKey<'a> {
    fn compare(self, other: WrittenFactKey<'_>) -> Ordering {
        match (self, other) {
            (Self::Atomic(left), WrittenFactKey::Atomic(right)) => left.cmp(&right),
            (Self::Connective(left), WrittenFactKey::Connective(right)) => left.cmp_written(right),
            (Self::Atomic(_), WrittenFactKey::Connective(_)) => Ordering::Less,
            (Self::Connective(_), WrittenFactKey::Atomic(_)) => Ordering::Greater,
        }
    }
}

impl StoredConditionTerm {
    pub(in crate::kernel) fn matches_written_field(&self, other: &Self) -> bool {
        self.with_written_key(|left| other.with_written_key(|right| left.compare(right).is_eq()))
    }

    fn with_written_key<R>(&self, read: impl FnOnce(WrittenFactKey<'_>) -> R) -> R {
        let root = &self.0;
        if matches!(
            root.node(),
            KernelTermNode::If { .. } | KernelTermNode::BoolEqual { .. }
        ) {
            return read(WrittenFactKey::Connective(BooleanOperandView::Shared(root)));
        }
        self.with_atomic_identity(|identity| read(WrittenFactKey::Atomic(identity)))
    }
}

impl Ord for WrittenConditionKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .with_written_key(|left| other.0.with_written_key(|right| left.compare(right)))
    }
}
impl PartialOrd for WrittenConditionKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl PartialEq for WrittenConditionKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for WrittenConditionKey {}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::kernel) struct ConditionFacts(FactMap<WrittenConditionKey, bool>);

impl ConditionFacts {
    pub(in crate::kernel) fn with_inserted(&self, key: StoredConditionTerm, value: bool) -> Self {
        Self(self.0.with_inserted(WrittenConditionKey(key), value))
    }

    pub(in crate::kernel) fn get(&self, condition: &StoredConditionTerm) -> Option<&bool> {
        condition.with_written_key(|key| self.get_key(key))
    }

    fn get_key(&self, key: WrittenFactKey<'_>) -> Option<&bool> {
        self.0
            .get_by(|stored| stored.0.with_written_key(|other| key.compare(other)))
    }

    pub(in crate::kernel) fn stored_value(&self, condition: &StoredConditionTerm) -> Option<bool> {
        if self.is_empty() {
            return None;
        }
        condition.with_written_key(|key| self.get_key(key).copied())
    }

    pub(in crate::kernel) fn admitted_condition(
        &self,
        query: &StoredConditionTerm,
    ) -> Option<(&StoredConditionTerm, bool)> {
        let (source, value) = self.0.get_key_value(&WrittenConditionKey(query.clone()))?;
        Some((&source.0, *value))
    }

    pub(in crate::kernel) fn stored_premise(
        &self,
        query: &StoredConditionTerm,
        truth: bool,
    ) -> Option<Proposition> {
        let (source, value) = self.admitted_condition(query)?;
        (value == truth).then(|| Proposition::condition_is(source.clone(), truth))
    }

    fn atomic_fact(&self, identity: ConditionIdentity<'_>) -> Option<(&StoredConditionTerm, bool)> {
        let query = WrittenFactKey::Atomic(identity);
        self.0
            .get_key_value_by(|stored| stored.0.with_written_key(|key| query.compare(key)))
            .map(|(source, truth)| (&source.0, *truth))
    }

    pub(in crate::kernel) fn retained_comparison_fact(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<(&StoredConditionTerm, bool)> {
        self.atomic_fact(ConditionIdentity::retained_machine_predicate(
            BitvectorComparisonOp::Compare(format, relation),
            operands,
        ))
    }

    /// Probe the overflow fact `StoredConditionTerm::written_overflow` would
    /// spell for these operands, without building its condition root.
    pub(in crate::kernel) fn retained_overflow_value(
        &self,
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        self.atomic_fact(ConditionIdentity::retained_machine_predicate(
            BitvectorComparisonOp::Overflows(format, op),
            operands,
        ))
        .map(|(_, value)| value)
    }

    /// Order evidence cites the admitted spelling. A UInt32 literal in an
    /// Int32 premise has the same bits read as signed. The written pair
    /// constructor folds two literals, while retained order steps can still
    /// cite a structural comparison.
    pub(in crate::kernel) fn signed_order_fact(
        &self,
        relation: CompareRelation,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Option<(&StoredConditionTerm, bool)> {
        if matches!(
            [left, right],
            [MachineOperandView::Old(_), MachineOperandView::Old(_)]
        ) && let [Some(a), Some(b)] = [left, right].map(MachineOperandView::written_word32)
        {
            return self.atomic_fact(ConditionIdentity::Constant(
                relation.holds(a as i32, b as i32),
            ));
        }
        let signed = |operand: MachineOperandView<'_>| {
            let (MachineIntegerType::UInt32, bits) = operand.written_literal_bits()? else {
                return None;
            };
            Some(crate::kernel::KernelTerm::int32_literal(bits as u32))
        };
        let (a, b) = (signed(left), signed(right));
        self.retained_comparison_fact(
            MachineIntegerType::Int32,
            relation,
            [
                a.as_ref().map_or(left, MachineOperandView::Shared),
                b.as_ref().map_or(right, MachineOperandView::Shared),
            ],
        )
    }

    pub(in crate::kernel) fn signed_word_comparison_view_fact(
        &self,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<(&StoredConditionTerm, bool)> {
        if matches!(
            operands,
            [MachineOperandView::Old(_), MachineOperandView::Old(_)]
        ) {
            return self.signed_order_fact(relation, operands);
        }
        let constant = |operand: MachineOperandView<'_>| {
            operand
                .written_word32()
                .or_else(|| operand.word32_constant())
        };
        if let [Some(a), Some(b)] = operands.map(constant) {
            return self.atomic_fact(ConditionIdentity::Constant(
                relation.holds(a as i32, b as i32),
            ));
        }
        self.retained_comparison_fact(MachineIntegerType::Int32, relation, operands)
    }

    pub(super) fn get_atomic(&self, key: ConditionIdentity<'_>) -> Option<bool> {
        self.get_key(WrittenFactKey::Atomic(key)).copied()
    }

    pub(in crate::kernel) fn len(&self) -> usize {
        self.0.len()
    }
    pub(in crate::kernel) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub(in crate::kernel) fn shares_root_with(&self, other: &Self) -> bool {
        self.0.shares_root_with(&other.0)
    }

    #[track_caller]
    pub(in crate::kernel) fn scan_stored_for_upkeep(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&StoredConditionTerm, &bool)> {
        self.0.scan_for_upkeep().map(|(key, v)| (&key.0, v))
    }

    #[track_caller]
    pub(in crate::kernel) fn stored_explicit_input(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&StoredConditionTerm, &bool)> {
        self.0.scan_explicit_input().map(|(key, v)| (&key.0, v))
    }

    #[track_caller]
    pub(in crate::kernel) fn scan_stored_for_search<'a>(
        &'a self,
        permission: &crate::SearchPermission,
    ) -> impl DoubleEndedIterator<Item = (&'a StoredConditionTerm, &'a bool)> + use<'a> {
        self.0
            .scan_for_search(permission)
            .map(|(key, v)| (&key.0, v))
    }

    #[cfg(test)]
    #[track_caller]
    pub(in crate::kernel) fn iter_stored(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&StoredConditionTerm, &bool)> {
        self.0.iter().map(|(key, v)| (&key.0, v))
    }
}

#[cfg(test)]
impl FromIterator<(StoredConditionTerm, bool)> for ConditionFacts {
    fn from_iter<I: IntoIterator<Item = (StoredConditionTerm, bool)>>(facts: I) -> Self {
        facts
            .into_iter()
            .fold(Self::default(), |facts, (condition, value)| {
                facts.with_inserted(condition, value)
            })
    }
}
