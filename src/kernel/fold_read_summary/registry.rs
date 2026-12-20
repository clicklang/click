//! Test registry shared by kernel framing checks and Surface lowering tests.

use super::*;
use std::collections::BTreeMap;
use std::sync::Arc;

/// What the test registry holds for one declared name.
#[derive(Clone, Debug)]
enum RegisteredFoldRead {
    Checked(Arc<CheckedFoldReadSummary>),
    Declined(FoldReadDecline),
    /// Two different bodies were registered under one name in this test.
    /// Neither may govern framing, because unfolding might use the other.
    Conflicting,
}

thread_local! {
    /// The read summary of each registered `Integer` function, recorded once
    /// per test case from the declared body, keyed by name and
    /// guarded by the body's fingerprint.
    static FOLD_READ_SUMMARIES: std::cell::RefCell<
        BTreeMap<String, (u64, RegisteredFoldRead)>,
    > = const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// Records one declared body and its checked summary (or decline) for this
/// test case. Registering a *different* body under a name already
/// registered makes that name unusable for the rest of the case. Framing
/// needs a summary of the exact body that unfolding states.
pub fn register_fold_read_definition(definition: FoldReadDefinition) {
    let fingerprint = definition.fingerprint();
    let checked = match CheckedFoldReadSummary::check(&definition) {
        Ok(summary) => RegisteredFoldRead::Checked(Arc::new(summary)),
        Err(decline) => RegisteredFoldRead::Declined(decline),
    };
    FOLD_READ_SUMMARIES.with(|registry| {
        let mut registry = registry.borrow_mut();
        match registry.get_mut(&definition.name) {
            Some((recorded, _)) if *recorded == fingerprint => {}
            Some(entry) => entry.1 = RegisteredFoldRead::Conflicting,
            None => {
                registry.insert(definition.name.clone(), (fingerprint, checked));
            }
        }
    });
}

pub fn clear_fold_read_summaries() {
    FOLD_READ_SUMMARIES.with(|registry| registry.borrow_mut().clear());
}

/// Why no summary governs a name, for a refusal to print.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoldReadUnavailable {
    NotRegistered,
    Declined(FoldReadDecline),
    Conflicting,
}

pub fn registered_fold_read_summary(
    name: &str,
) -> Result<Arc<CheckedFoldReadSummary>, FoldReadUnavailable> {
    crate::instrumentation::record_deterministic_work(1);
    FOLD_READ_SUMMARIES.with(|registry| match registry.borrow().get(name) {
        None => Err(FoldReadUnavailable::NotRegistered),
        Some((_, RegisteredFoldRead::Checked(summary))) => Ok(summary.clone()),
        Some((_, RegisteredFoldRead::Declined(decline))) => {
            Err(FoldReadUnavailable::Declined(decline.clone()))
        }
        Some((_, RegisteredFoldRead::Conflicting)) => Err(FoldReadUnavailable::Conflicting),
    })
}
