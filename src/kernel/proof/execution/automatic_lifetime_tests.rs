use super::*;
use crate::kernel::int32;

#[test]
fn automatic_lifetime_event_rejects_active_local_borrow_and_forged_retirement() {
    use crate::kernel::borrows::{BorrowLedger, plan_stable_view_transfer};
    use crate::kernel::prelude::CheckedResourceFact;
    use crate::kernel::{ResourceStateSource, ResourceTransferRole};
    let state = ExecutionState::new()
        .with_local("selected", int32(5))
        .with_memory(SymbolicMemory::new().with_block("local:selected", 4));
    let pointer = state.locals().slot("selected").unwrap().clone();
    let viewed = ResourceFact::view_memory(crate::kernel::test_terms::int32_literal_range(
        pointer.clone(),
        0,
        1,
    ));
    let ledger = BorrowLedger::new();
    let caller = ledger.fresh_participant().unwrap();
    let callee = ledger.fresh_participant().unwrap();
    let assumptions = PureFactContext::new();
    let mut plan = plan_stable_view_transfer(
        &ResourceContext::new(),
        &[],
        &assumptions,
        &ledger,
        caller,
        callee,
    )
    .unwrap();
    plan.lend_local_views(
        state.memory(),
        &[CheckedResourceFact {
            fact: viewed,
            role: ResourceTransferRole::Borrow,
            state_source: ResourceStateSource::Entry,
            clause_position: None,
            section_index: None,
            selected_mutex_source: None,
            mutex_storage: None,
        }],
        &assumptions,
    )
    .unwrap();
    let state = state
        .with_borrow_ledger(Some(plan.ledger.clone()))
        .with_borrow_participant(Some(caller));
    let names = vec!["selected".into()];
    let mut core = ExecutionProofCore::at_entry(state.clone(), ExecutionFrontier::default());
    assert!(
        core.record_automatic_lifetime_end(&state, &names, &PureFactContext::new())
            .is_err()
    );
    let forged = CheckedAutomaticLifetimeEnd {
        before_state: state.clone(),
        names,
        after_state: state
            .clone()
            .with_memory(state.memory().clone().without_local_block(&pointer.base)),
    };
    assert!(
        forged
            .advance_checked(&state, &PureFactContext::new())
            .is_none()
    );
}

#[test]
fn automatic_lifetime_event_rejects_forged_mutex_storage_retirement() {
    let state = ExecutionState::new()
        .with_local("holder", int32(0))
        .with_memory(SymbolicMemory::new().with_block("local:holder", 48));
    let state = crate::kernel::test_terms::own_local_block(state, "local:holder", 48);
    let address = state.locals().slot("holder").unwrap().offset_by_bytes(8);
    let context = crate::kernel::mutexes::MutexContext::new(state)
        .initialize_empty(address.clone(), 40)
        .unwrap();
    let state = context.state();
    let names = vec!["holder".into()];
    let mut core = ExecutionProofCore::at_entry(state.clone(), ExecutionFrontier::default());
    assert!(matches!(
        core.record_automatic_lifetime_end(state, &names, &PureFactContext::new()),
        Err(RuntimeError::MutexStorageScopeEnd { .. })
    ));
    let forged = CheckedAutomaticLifetimeEnd {
        before_state: state.clone(),
        names: names.clone(),
        after_state: state
            .clone()
            .with_memory(state.memory().clone().without_local_block(&address.base)),
    };
    assert!(
        forged
            .advance_checked(state, &PureFactContext::new())
            .is_none()
    );
    assert_eq!(core.reached_state(), state);
    let destroyed = context
        .destroy(&address, &PureFactContext::new())
        .unwrap()
        .into_state();
    let mut core = ExecutionProofCore::at_entry(destroyed.clone(), ExecutionFrontier::default());
    let after = core
        .record_automatic_lifetime_end(&destroyed, &names, &PureFactContext::new())
        .unwrap();
    let events = core.execution_evidence[0].to_vec();
    let CheckedExecutionEvent::AutomaticLifetimeEnd(event) = &events[0] else {
        panic!("missing scope event")
    };
    assert_eq!(
        event.advance_checked(&destroyed, &PureFactContext::new()),
        Some(after)
    );
}

#[test]
fn automatic_lifetime_end_records_the_retired_storage_footprint() {
    let state = ExecutionState::new()
        .with_local("selected", int32(5))
        .with_memory(SymbolicMemory::new().with_block("local:selected", 4));
    let state = crate::kernel::test_terms::own_local_block(state, "local:selected", 4);
    let slot = state.locals().slot("selected").unwrap().clone();
    let mut core = ExecutionProofCore::at_entry(state.clone(), ExecutionFrontier::default());
    let after = core
        .record_automatic_lifetime_end(&state, &["selected".into()], &PureFactContext::new())
        .unwrap();
    let footprint = core
        .last_footprint
        .as_ref()
        .expect("scope cleanup has a footprint");
    assert_eq!(footprint.before, *state.memory());
    assert_eq!(footprint.after, *after.memory());
    assert_eq!(footprint.before_point.id(), state.program_point().id());
    assert_eq!(footprint.after_point.id(), after.program_point().id());
    let retired = Resource::Memory(crate::kernel::test_terms::int32_width_range(slot, 0, 4, 1));
    assert!(footprint.complete);
    assert!(footprint.members.contains(&retired));
    let statement =
        crate::kernel::RegionFootprint::transition("region(0).footprint".into(), &state, &state);
    let whole_statement = crate::kernel::RegionFootprint::with_scope_cleanup(&statement, footprint);
    let outside = Resource::Memory(crate::kernel::test_terms::int32_width_range(
        SymbolicMemory::frame_local_pointer(0, "outside"),
        0,
        4,
        1,
    ));
    assert!(crate::kernel::region_footprint::separate_using(
        &Resource::Footprint(whole_statement),
        &outside,
        &PureFactContext::new(),
    ));
    assert!(!crate::kernel::region_footprint::separate_using(
        &Resource::Footprint(footprint.clone()),
        &retired,
        &PureFactContext::new(),
    ));
    core.record_automatic_lifetime_end(&after, &[], &PureFactContext::new())
        .unwrap();
    assert!(
        core.last_footprint.is_none(),
        "no-op cleanup must not repeat the previous effect"
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/execution/automatic_lifetime_tests.rs");
}
