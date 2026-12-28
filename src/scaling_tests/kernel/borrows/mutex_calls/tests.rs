// Scaling tests of `src/kernel/borrows/mutex_calls.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn suspended_mutex_share_recovery_scales_with_worker_count() {
    use crate::kernel::mutexes::{MutexContext, follow_joined_uses};
    let mutex = Address::symbolic(Variable(100));
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let ledger = BorrowLedger::new();
        let caller = ledger.fresh_participant().unwrap();
        let worker = ledger.fresh_participant().unwrap();
        let state = MutexContext::new(ExecutionState::new())
            .initialize_empty(mutex.clone(), 40)
            .unwrap()
            .into_state();
        let owner = state.resources.mutex_live_at(&mutex).unwrap().clone();
        let assumptions = PureFactContext::new();
        let (((), work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut ledger = ledger;
                let mut resources = state.resources.clone();
                let mut source = owner.clone();
                let mut workers = Vec::new();
                for _ in 0..size {
                    let plan = MutexUseCallTransfer::prepare_suspended(
                        &ledger,
                        caller,
                        worker,
                        &resources,
                        &source,
                        &assumptions,
                    )
                    .unwrap();
                    ledger = plan.ledger.clone();
                    resources = plan.caller_resources.clone();
                    source = resources.mutex_use_at(&mutex).unwrap().clone();
                    workers.push(plan);
                }
                let mut held = MutexContext::new(
                    state
                        .with_resource_context(resources)
                        .with_borrow_participant(Some(caller))
                        .with_borrow_ledger(Some(ledger)),
                )
                .acquire_selected(&mutex, Some(&source), None, &assumptions)
                .unwrap()
                .into_state();
                // Oldest first leaves a chain to reunite at the end. Collect
                // the other half newest first to move the pin at each merge.
                workers[size / 2..].reverse();
                for plan in workers {
                    let returned = plan
                        .finish_suspended_checked_ledger(
                            held.borrow_ledger.take().unwrap(),
                            std::mem::take(&mut held.resources),
                            &plan.callee_resources,
                            held.mutex_ledger.as_ref(),
                            &assumptions,
                        )
                        .unwrap();
                    held.borrow_ledger = Some(returned.ledger);
                    held.resources = returned.caller_resources;
                    follow_joined_uses(&mut held, &returned.authority_updates);
                }
                assert!(
                    held.resources
                        .unique_owned_occurrence_for_fact(&owner)
                        .is_some()
                );
                let held = MutexContext::new(held);
                assert!(held.destroy(&mutex, &assumptions).is_err());
                held.release_selected(&mutex, Some(&owner), None, &assumptions)
                    .unwrap()
                    .destroy(&mutex, &assumptions)
                    .unwrap();
            })
        });
        samples.push((size, work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 6 && pair[1].2 <= pair[0].2 * 6,
            "mutex worker share recovery must scale near-linearly: {samples:?}"
        );
    }
}

#[test]
fn use_call_partition_and_return_ignore_unrelated_resources() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let ledger = BorrowLedger::new();
        let caller = ledger.fresh_participant().unwrap();
        let callee = ledger.fresh_participant().unwrap();
        let mut resources = ResourceContext::new().unchecked_with_fact(owner());
        for index in 0..size {
            resources = resources.unchecked_with_fact(token(&format!("frame {index}")));
        }
        let ((returned, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let plan = MutexUseCallTransfer::prepare(
                    &ledger,
                    caller,
                    callee,
                    &resources,
                    &owner(),
                    &PureFactContext::new(),
                )
                .unwrap();
                plan.recheck_entry(&ledger).unwrap();
                plan.finish(
                    &plan.ledger,
                    callee,
                    &plan.callee_resources,
                    &[],
                    &PureFactContext::new(),
                )
                .unwrap()
            })
        });
        assert_eq!(returned.caller_resources.facts().len(), size + 1);
        samples.push((size, work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 2 && pair[1].2 <= pair[0].2 * 2,
            "call boundary scans unrelated frame: {samples:?}"
        );
    }
}

#[test]
fn use_call_return_recheck_scales_with_explicit_certificate_delta() {
    let mut samples = Vec::new();
    for size in [16, 32, 64, 128] {
        let (_, plan) = plan();
        let mut ledger = plan.ledger.clone();
        let mut steps = Vec::new();
        for _ in 0..size {
            let (held, hold, step) = ledger
                .hold_authority_with_transition(plan.usage.0, plan.callee)
                .unwrap();
            steps.push(step);
            let (released, step) = held.release_with_transition(hold, plan.callee).unwrap();
            steps.push(step);
            ledger = released;
        }
        let ((returned, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                plan.finish(
                    &ledger,
                    plan.callee,
                    &plan.callee_resources,
                    &steps,
                    &PureFactContext::new(),
                )
                .unwrap()
            })
        });
        assert!(returned.ledger.invariant_holds());
        samples.push((size, work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 3 && pair[1].2 <= pair[0].2 * 3,
            "return recheck exceeds explicit delta growth: {samples:?}"
        );
    }
}

#[test]
fn integrated_use_planner_reserves_and_recovers_without_scanning_the_frame() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let ledger = BorrowLedger::new();
        let caller = ledger.fresh_participant().unwrap();
        let callee = ledger.fresh_participant().unwrap();
        let mut resources = ResourceContext::new().unchecked_with_fact(owner());
        for index in 0..size {
            resources = resources.unchecked_with_fact(token(&format!("frame {index}")));
        }
        let required = CheckedResourceFact {
            fact: ResourceFact::own(Resource::MutexUse(crate::kernel::MutexUseIdentity {
                binding: None,
                protected: None,
                initialization: None,
                mutex: Address::symbolic(Variable(100)),
            })),
            role: ResourceTransferRole::Borrow,
            state_source: ResourceStateSource::Entry,
            clause_position: None,
            section_index: Some(0),
            selected_mutex_source: None,
            mutex_storage: None,
        };
        let assumptions = PureFactContext::new();
        let ((recovered, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let plan = plan_stable_view_transfer_with_bindings_and_composites_for_worker(
                    &resources,
                    std::slice::from_ref(&required),
                    &assumptions,
                    &ledger,
                    caller,
                    callee,
                    &BorrowBindings::default(),
                    &BTreeMap::new(),
                    false,
                )
                .unwrap();
                plan.recheck_entry(&ledger).unwrap();
                let entry = plan.ledger.clone();
                let recovered = plan
                    .recover_stable_views(&assumptions, &BTreeMap::new(), &[])
                    .unwrap();
                assert_eq!(
                    recovered.recheck_transitions(&entry, caller).unwrap(),
                    recovered.terminal_ledger
                );
                recovered
            })
        });
        assert_eq!(recovered.ledger, ledger);
        assert!(recovered.resources.satisfies_fact(&owner(), &assumptions));
        assert_eq!(recovered.resources.facts().len(), size + 1);
        assert!(
            plan_stable_view_transfer_with_bindings_and_composites_for_worker(
                &resources,
                &[required.clone(), required.clone()],
                &assumptions,
                &ledger,
                caller,
                callee,
                &BorrowBindings::default(),
                &BTreeMap::new(),
                false
            )
            .is_err()
        );
        let suspended = plan_stable_view_transfer_with_bindings_and_composites_for_worker(
            &resources,
            &[required],
            &assumptions,
            &ledger,
            caller,
            callee,
            &BorrowBindings::default(),
            &BTreeMap::new(),
            true,
        )
        .unwrap();
        suspended.recheck_entry(&ledger).unwrap();
        let entry = suspended.ledger.clone();
        let retained = suspended.caller_resources_after_requirements.clone();
        let recovered = suspended
            .recover_suspended_views(
                entry.clone(),
                retained,
                BorrowBindings::default(),
                BTreeMap::new(),
                &assumptions,
            )
            .unwrap();
        assert_eq!(
            recovered.recheck_transitions(&entry, caller).unwrap(),
            recovered.ledger
        );
        assert!(recovered.resources.satisfies_fact(&owner(), &assumptions));
        assert_ne!(recovered.ledger, ledger);
        samples.push((size, work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 2 && pair[1].2 <= pair[0].2 * 2,
            "integrated use planner scans unrelated frame: {samples:?}"
        );
    }
}
