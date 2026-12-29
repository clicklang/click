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

#[test]
fn packaged_guards_follow_the_selected_declarations() {
    use crate::kernel::program_expression::variable;
    use crate::kernel::{
        CompositeResourceDefinition, PreparedCompositeResourceDefinitions, program_parameter,
    };

    // Install the resource definitions once, as for a source file. Vary
    // both the depth of the selected package and the number of irrelevant
    // definitions. Every level renames the parameter.
    let sample = |depth: usize, unrelated: usize, count: usize| {
        let ty = ProgramType::Int32.ptr();
        let package = |i: usize, argument: ProgramExpression| {
            ResourceSpec::composite(
                ResourceAccessMode::Own,
                format!("level_{i}"),
                vec![argument],
                vec![ty],
            )
        };
        let definitions = (0..depth + unrelated)
            .map(|i| {
                let formal = format!("slot_{i}");
                let arg = variable(formal.clone());
                let child = if i + 1 < depth {
                    package(i + 1, arg)
                } else {
                    ResourceSpec::new(
                        ResourceTerm::MutexGuard {
                            mutex: Box::new(arg),
                            state_source: ResourceStateSource::Current,
                        },
                        ResourceAccessMode::Own,
                        ResourceQuantity::One,
                        ResourceTransferRole::Consume,
                        ResourceStateSource::Current,
                    )
                    .unwrap()
                };
                CompositeResourceDefinition::new(
                    format!("level_{i}"),
                    vec![program_parameter(formal, ty)],
                    None,
                    false,
                    vec![child],
                    vec![],
                )
            })
            .collect();
        let prepared = PreparedCompositeResourceDefinitions::new(definitions);
        let mut parameters = Vec::new();
        let mut uses = Vec::new();
        let mut outputs = Vec::new();
        for i in 0..count {
            let name = format!("arg_{i}");
            let pointer = variable(name.clone());
            parameters.push(program_parameter(name, ty));
            uses.push(
                ResourceSpec::new(
                    ResourceTerm::MutexUse {
                        mutex: Box::new(pointer.clone()),
                        protected: None,
                        state_source: ResourceStateSource::Current,
                    },
                    ResourceAccessMode::Own,
                    ResourceQuantity::One,
                    ResourceTransferRole::Borrow,
                    ResourceStateSource::Entry,
                )
                .unwrap(),
            );
            outputs.push(
                package(0, pointer)
                    .with_role(ResourceTransferRole::Produce)
                    .with_state_source(ResourceStateSource::Post),
            );
        }
        outputs.reverse();
        outputs.extend(uses.iter().cloned());
        let contract = program_function(ProgramType::Void, "give_out", parameters, program_skip())
            .with_prepared_composite_resource_definitions(&prepared);
        let (function, work) = crate::instrumentation::measure_deterministic_work(|| {
            contract.with_resource_summary(uses, outputs)
        });
        let guards = &function.contract_interface().resource_transfer_rule.guards;
        assert_eq!(guards.refusal, None);
        assert_eq!(guards.output_count, count);
        for i in 0..count {
            assert_eq!(guards.by_use[&i].produced, Some(count - 1 - i));
        }
        work
    };
    let depths = [4, 16, 64].map(|n| sample(n, 0, 1));
    let siblings = [4, 16, 64].map(|n| sample(3, 0, n));
    let unrelated = [4, 32, 256].map(|n| sample(3, n, 1));
    for samples in [depths, siblings] {
        for pair in samples.windows(2) {
            assert!(
                pair[0] < pair[1] && pair[1] <= 6 * pair[0] + 1,
                "guard projection should track the selected declarations: {samples:?}"
            );
        }
    }
    assert!(
        unrelated[2] <= 2 * unrelated[0] + 1,
        "guard projection visits unrelated definitions: {unrelated:?}"
    );
}
