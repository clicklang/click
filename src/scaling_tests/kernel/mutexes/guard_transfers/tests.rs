// Scaling tests of `src/kernel/mutexes/guard_transfers.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn helper_transfers_ignore_unrelated_resources_protocols_and_history() {
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let function = function(
            &format!("helper_scaling_{size}"),
            ResourceTransferRole::Produce,
        );
        let mut state = input(&function, false);
        let source = state
            .resources
            .mutex_use_candidate_at(&mutex())
            .unwrap()
            .clone();
        let holder = state.borrow_participant.unwrap();
        for index in 0..size {
            let marker = ResourceFact::own(Resource::Token {
                name: format!("unrelated_helper_frame_{index}"),
                arguments: vec![].into(),
            });
            state.resources = state.resources.unchecked_with_fact(marker.clone());
            let support = state
                .resources
                .unique_owned_occurrence_for_fact(&marker)
                .unwrap()
                .0;
            let (ledger, other) = state
                .borrow_ledger
                .as_ref()
                .unwrap()
                .borrowed_mutex_use_input(holder, support, Address::symbolic(Variable(900 + index)))
                .unwrap();
            state.resources = state
                .resources
                .unchecked_with_fact(ledger.mutex_use_resource(other.usage, holder).unwrap());
            state.borrow_ledger = Some(ledger);
            let (held, _) = transfer(&state, &source, None, &assumptions).unwrap();
            let guard = crate::kernel::mutexes::guard_resource(&held, &mutex(), false).unwrap();
            state = transfer(&held, &source, Some(&guard), &assumptions)
                .unwrap()
                .0;
        }
        let ((released, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let (held, _) = transfer(&state, &source, None, &assumptions).unwrap();
                assert!(permits_return(&held));
                let guard = crate::kernel::mutexes::guard_resource(&held, &mutex(), false).unwrap();
                let (released, _) = transfer(&held, &source, Some(&guard), &assumptions).unwrap();
                released
            })
        });
        assert_eq!(
            released.resources.facts().len(),
            state.resources.facts().len()
        );
        samples.push((work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= pair[0].0 * 2 + 1 && pair[1].1 <= pair[0].1 * 2 + 1,
            "mutex helper transition scans unrelated frame or history: {samples:?}"
        );
    }
}

#[test]
fn guard_transfer_work_tracks_the_selected_clauses() {
    use crate::kernel::functions::CheckedResourceFact;
    let mut samples = Vec::new();
    for size in [4, 16, 64] {
        let mut context = MutexContext::new(ExecutionState::new());
        let mut uses = Vec::new();
        let mut guards = Vec::new();
        let mut inputs = Vec::new();
        let mut required = ResourceContext::new();
        for i in 0..size {
            let address = mutex().offset_by_bytes(i * 64);
            context = context.initialize_empty(address.clone(), 40).unwrap();
            let source = context
                .state()
                .resources
                .mutex_live_at(&address)
                .unwrap()
                .clone();
            let fact = crate::kernel::mutexes::use_resource(context.state(), &address);
            required = required.unchecked_with_fact(fact.clone());
            let access = spec_at(false, ResourceTransferRole::Borrow, i);
            inputs.push(CheckedResourceFact {
                fact,
                role: ResourceTransferRole::Borrow,
                state_source: ResourceStateSource::Entry,
                clause_position: None,
                section_index: Some(i as usize),
                selected_mutex_source: Some(Arc::new((
                    access.authority_binding().unwrap().0,
                    source,
                ))),
                mutex_storage: Some(Arc::new(crate::kernel::mutexes::storage_range(
                    &address, 40,
                ))),
            });
            uses.push(access);
            guards.push(spec_at(true, ResourceTransferRole::Produce, i));
        }
        guards.reverse();
        guards.extend(uses.iter().cloned());
        let ((call, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let function =
                    program_function(ProgramType::Void, "many_guards", vec![], program_skip())
                        .with_resource_summary(uses, guards);
                assert!(
                    crate::kernel::guard_contract_refusal(function.contract_interface()).is_none()
                );
                GuardCall::prepare(
                    context.state(),
                    function.contract_interface(),
                    &mut inputs,
                    required,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap()
                .0
            })
        });
        let ledger = call.ledger.as_ref().unwrap();
        assert_eq!(ledger.storage.locked_count, size as usize);
        samples.push((work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= pair[0].0 * 8 + 1 && pair[1].1 <= pair[0].1 * 8 + 1,
            "four times as many guard transfers should cost near-linear work: {samples:?}"
        );
    }
}
