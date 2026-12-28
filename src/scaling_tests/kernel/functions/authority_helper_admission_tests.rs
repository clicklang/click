// Scaling tests of src/kernel/functions/authority_contracts.rs and summary_transfer.rs.
use super::*;

#[test]
fn acquired_member_transfers_scale_with_changed_populations() {
    let sample = |changes: usize, unrelated: usize| {
        let _session = crate::kernel::VerificationSession::enter();
        let description = |index: usize| {
            let pointer = crate::kernel::test_terms::int32_pointer(Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(990_000 + index as u64)),
            ));
            ResourceDescription::new(
                "member".into(),
                vec![pointer.into()].into(),
                ResourceFieldSchema::new(vec![]).unwrap(),
            )
        };
        let mut entry = ExecutionState::new().with_population_creation_tracking();
        let mut events = entry.population_effects.creation.clone().unwrap();
        for index in changes..changes + unrelated {
            events = events
                .import_acquired_control_population(&description(index), 0, None)
                .unwrap();
        }
        Arc::make_mut(&mut entry.population_effects).creation = Some(events.clone());
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        let mut checked = Vec::new();
        let assumptions = PureFactContext::new();
        for index in 0..changes {
            let anchor = format!("p{index}");
            let access = control_use(&anchor);
            inputs.push(access.clone());
            outputs.push(access);
            let population = description(index);
            checked.push(CheckedResourceFact {
                fact: ResourceFact::own(Resource::Composite {
                    name: population.family().into(),
                    arguments: population.arguments().clone(),
                }),
                section_index: Some(inputs.len()),
                role: ResourceTransferRole::Consume,
                state_source: ResourceStateSource::Entry,
                clause_position: None,
                selected_mutex_source: None,
                mutex_storage: None,
            });
            inputs.push(
                controlled_resource("member", &anchor).with_role(ResourceTransferRole::Consume),
            );
            events = events
                .import_acquired_control_population(&population, 1, None)
                .unwrap()
                .checked_member_exchange_quantity(
                    &AddressBase::ExternalArgument,
                    &population,
                    false,
                    &KernelTerm::int32_literal(1),
                    &assumptions,
                )
                .unwrap()
                .0;
        }
        let mut exit = entry.clone();
        Arc::make_mut(&mut exit.population_effects).creation = Some(events);
        let (function, compile) = crate::instrumentation::measure_deterministic_work(|| {
            acquired_contract(inputs, outputs)
        });
        let interface = function.contract_interface();
        assert_eq!(
            interface
                .resource_transfer_rule
                .acquired_members
                .consumed
                .len(),
            changes
        );
        assert!(authority_supports_resource_contract(interface));
        // The checked clauses supply the anchors. Re-evaluating them would
        // require locals absent from this state.
        let (((), matched), ledger) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                check_population_changes_at_return(
                    &entry,
                    &exit,
                    Some(&checked),
                    &[],
                    interface,
                    &assumptions,
                    &mut ExecutionBudget::beside_live_state(),
                )
                .unwrap()
                .unwrap()
            })
        });
        (compile, matched, ledger)
    };
    let explicit = [4, 16, 64].map(|size| sample(size, 4));
    assert!(
        explicit[0].0 > 0 && explicit[0].1 > 0 && explicit[0].2 > 0,
        "{explicit:?}"
    );
    for pair in explicit.windows(2) {
        assert!(
            pair[1].0 <= pair[0].0 * 7 && pair[1].1 <= pair[0].1 * 7 && pair[1].2 <= pair[0].2 * 8,
            "{explicit:?}"
        );
    }
    let ambient = [16, 64, 256].map(|size| sample(1, size));
    for pair in ambient.windows(2) {
        assert_eq!((pair[0].0, pair[0].1), (pair[1].0, pair[1].1));
        assert!(pair[1].2 <= pair[0].2 * 2 + 16, "{ambient:?}");
    }
}

#[test]
fn returned_member_uses_only_the_proved_pointer() {
    let samples = [3_u64, 12, 48].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let function = program_function(ProgramType::Void, "issue", vec![], ProgramStatement::Skip)
            .with_composite_resource_definitions(vec![
                CompositeResourceDefinition::new(
                    "member",
                    vec![program_parameter("p", ProgramType::Int32.ptr())],
                    None,
                    false,
                    vec![],
                    vec![],
                )
                .with_authorized(true),
            ]);
        let alias = |id| {
            Pointer::new(
                Address::symbolic(Variable(1_887_000 + id)),
                ProgramType::Int32.ptr(),
            )
        };
        let original = |id| {
            Pointer::new(
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::variable(Variable(1_888_000 + id)),
                ),
                ProgramType::Int32.ptr(),
            )
        };
        let mut facts = PureFactContext::new();
        for id in 0..size {
            facts = facts.assume_condition_field(
                StoredConditionTerm::written_pointer_equal(&alias(id), &original(id)),
                true,
            );
        }
        let id = size / 2;
        let addresses = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(alias(id).address(), original(id).address()),
            true,
        );
        // The selected pointer has one source among unrelated equations,
        // or many explicit sources. Neither case may walk an alias class.
        let ambiguous = (0..size).fold(facts.clone(), |context, next| {
            context.assume_condition_field(
                StoredConditionTerm::written_pointer_equal(&alias(id), &original(next)),
                true,
            )
        });
        let member = |pointer| {
            ResourceFact::own(Resource::Composite {
                name: "member".into(),
                arguments: vec![ProgramValue::Pointer(pointer).into()].into(),
            })
        };
        let output = member(alias(id));
        let bind =
            |context| bind_returned_member(function.contract_interface(), output.clone(), context);
        let (((), checked), indexed) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(bind(&facts), member(original(id)));
                assert_eq!(bind(&addresses), output);
                assert_eq!(bind(&ambiguous), output);
            })
        });
        (checked, indexed)
    });
    assert!(samples[0].1 > 0, "{samples:?}");
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= pair[0].0 * 2 + 8 && pair[1].1 <= pair[0].1 * 2 + 8,
            "{samples:?}"
        );
    }
}
