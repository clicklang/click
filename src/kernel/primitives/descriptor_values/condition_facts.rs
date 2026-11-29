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

impl Ord for WrittenConditionKey {
    fn cmp(&self, other: &Self) -> Ordering {
        let (left, right) = (self.0.old_form(), other.0.old_form());
        if std::ptr::eq(left, right) {
            Ordering::Equal
        } else {
            left.cmp(right)
        }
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

    pub(in crate::kernel) fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&bool>
    where
        OldConditionTerm: std::borrow::Borrow<Q>,
    {
        self.get_by_written(|stored| key.cmp(std::borrow::Borrow::borrow(stored)))
    }

    pub(super) fn get_by_written(
        &self,
        mut compare: impl FnMut(&OldConditionTerm) -> Ordering,
    ) -> Option<&bool> {
        self.0.get_by(|key| compare(key.0.old_form()))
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
    pub(in crate::kernel) fn scan_for_upkeep(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&OldConditionTerm, &bool)> {
        self.scan_stored_for_upkeep()
            .map(|(key, v)| (key.old_form(), v))
    }

    #[track_caller]
    pub(in crate::kernel) fn scan_explicit_input(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&OldConditionTerm, &bool)> {
        self.0
            .scan_explicit_input()
            .map(|(key, v)| (key.0.old_form(), v))
    }

    #[track_caller]
    pub(in crate::kernel) fn scan_for_search<'a>(
        &'a self,
        permission: &crate::SearchPermission,
    ) -> impl DoubleEndedIterator<Item = (&'a OldConditionTerm, &'a bool)> + use<'a> {
        self.0
            .scan_for_search(permission)
            .map(|(key, v)| (key.0.old_form(), v))
    }

    #[cfg(test)]
    #[track_caller]
    pub(in crate::kernel) fn iter(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&OldConditionTerm, &bool)> {
        self.0.iter().map(|(key, v)| (key.0.old_form(), v))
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
