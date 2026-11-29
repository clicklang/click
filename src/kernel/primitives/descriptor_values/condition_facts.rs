//! Condition indexes retain the admitted producer and order their
//! keys by the same written syntax used by native queries and fingerprints.
use super::*;
use crate::kernel::fact_collections::FactMap;
use std::cmp::Ordering;

#[derive(Clone, Debug)]
pub(in crate::kernel) struct WrittenConditionKey(pub(in crate::kernel) StoredConditionTerm);

impl std::borrow::Borrow<OldConditionTerm> for WrittenConditionKey {
    fn borrow(&self) -> &OldConditionTerm {
        self.0.old_form()
    }
}

impl StoredConditionTerm {
    fn written_order_view(&self) -> BooleanOperandView<'_> {
        if let Some(root) = self.root()
            && matches!(
                root.node(),
                KernelTermNode::BoolIf { .. } | KernelTermNode::BoolEqual { .. }
            )
            && root.cached_condition_output().is_none()
        {
            return BooleanOperandView::Shared(root);
        }
        BooleanOperandView::Native(self.old_form())
    }
}

impl Ord for WrittenConditionKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .written_order_view()
            .cmp_written(other.0.written_order_view())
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

    pub(in crate::kernel) fn get(&self, key: &OldConditionTerm) -> Option<&bool> {
        self.get_written_view(BooleanOperandView::Native(key))
    }

    pub(super) fn get_written_view(&self, key: BooleanOperandView<'_>) -> Option<&bool> {
        self.0
            .get_by(|stored| key.cmp_written(stored.0.written_order_view()))
    }

    pub(super) fn get_atomic(&self, key: ConditionIdentity<'_>) -> Option<bool> {
        self.0
            .get_by(|stored| match stored.0.written_order_view() {
                BooleanOperandView::Shared(_) => Ordering::Less,
                BooleanOperandView::Native(value) => key.cmp(&value.identity()),
            })
            .copied()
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
impl FromIterator<(OldConditionTerm, bool)> for ConditionFacts {
    fn from_iter<I: IntoIterator<Item = (OldConditionTerm, bool)>>(facts: I) -> Self {
        Self(
            facts
                .into_iter()
                .map(|(key, value)| {
                    (
                        WrittenConditionKey(StoredConditionTerm::from_native_input(key)),
                        value,
                    )
                })
                .collect(),
        )
    }
}
