use super::*;
use crate::kernel::{
    ResourceChildField, ResourceChildSpec, ResourceFieldType, VerificationSession,
};

/// Isolate the invariant operations from C parsing, selection and proof
/// search. Vary the ledger and the length of the selected path separately.
#[test]
fn shared_opening_uses_current_loan() {
    let _session = VerificationSession::enter();
    let schema = ResourceFieldSchema::new(vec![(
        "value".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let definition = |name| {
        CompositeResourceDefinition::new(
            name,
            vec![program_parameter("p", ProgramType::Int32)],
            None,
            false,
            vec![],
            vec![],
        )
        .with_instance_schema(Some(schema.clone()))
    };
    let binder = InstanceId::from_variable(Variable(90));
    let argument = || crate::kernel::program_expression::variable("p");
    let invariant = definition("invariant").with_children(vec![ResourceChildSpec {
        name: "cell".into(),
        resource: "leaf".into(),
        binding: binder,
        arguments: vec![SpecExpression::ProgramExpression(argument())],
        field_bindings: vec![ResourceChildField::Parent(0)],
    }]);
    let prepared = crate::kernel::PreparedCompositeResourceDefinitions::new(vec![
        invariant.clone(),
        definition("leaf").with_sealed(true),
    ]);
    let receiver = ResourceSpec::instance(
        binder,
        "cell".into(),
        schema.clone(),
        ResourceSpec::declared(
            ResourceFamily::Composite,
            ResourceAccessMode::Own,
            "leaf".into(),
            vec![argument()],
            vec![ProgramType::Int32],
            ResourceTransferRole::Borrow,
            ResourceStateSource::Current,
        )
        .unwrap(),
        ResourceTransferRole::Borrow,
        ResourceStateSource::Current,
    )
    .unwrap()
    .with_instance_access(InstanceAccess::Atomic, &prepared)
    .unwrap();
    let library = ProgramFunction::new(ProgramType::Int32, "op", vec![], ProgramStatement::Skip)
        .with_resource_summary(vec![receiver.clone()], vec![receiver]);
    let function =
        ProgramFunction::new(ProgramType::Int32, "client", vec![], ProgramStatement::Skip)
            .with_composite_resource_definitions(vec![
                invariant.clone(),
                definition("leaf").with_sealed(true),
            ]);
    let definitions = function.composite_resource_definitions();
    let make_instance = |i: u32| {
        ResourceInstance::new(
            InstanceId::from_variable(Variable(1000 + u64::from(i))),
            "invariant".into(),
            vec![int32(i).into()].into(),
            schema.clone(),
            vec![int32(0).into()].into(),
        )
        .unwrap()
    };
    let target = make_instance(0).identity();
    let run = |unrelated: u32, previous: usize| {
        let facts = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&facts);
        let mut ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        for i in 0..=unrelated {
            let instance = make_instance(i);
            let fact = ResourceFact::own(Resource::Instance(instance.clone()));
            resources = resources.unchecked_with_fact(fact.clone());
            let (support, _) = resources.unique_owned_occurrence_for_fact(&fact).unwrap();
            ledger = ledger
                .borrow_shared_input(holder, support, &instance)
                .unwrap();
        }
        let stranger = ledger.fresh_participant().unwrap();
        let mut state = ExecutionState::new()
            .with_resource_context(resources)
            .with_borrow_ledger(Some(ledger))
            .with_borrow_participant(Some(holder));
        let mut budget = ExecutionBudget::for_new_execution();
        let exchange = |state: &ExecutionState, budget: &mut ExecutionBudget| {
            let parent = state.owned_resource_instance(target).unwrap();
            assert!(state.resource_instance_fields(target).is_none());
            let stale = state.clone().with_borrow_participant(Some(stranger));
            assert!(stale.check_shared_input(parent).is_err());
            let mut open =
                open_shared_instance(state, parent, &invariant, definitions, &facts, budget)
                    .unwrap()
                    .state;
            let opening = open.shared_opening.unwrap();
            let mut map = ResourceBindings::new();
            map.insert_instance(binder, opening.child);
            let spent = opening.perform(library.contract_interface(), &map).unwrap();
            assert!(spent.perform(library.contract_interface(), &map).is_err());
            open.shared_opening = Some(spent);
            let closed = close_shared_instance(&open, parent, &invariant, definitions, &facts)
                .unwrap()
                .state;
            assert_ne!(
                parent.fields(),
                closed.owned_resource_instance(target).unwrap().fields()
            );
            closed
        };
        let (((), total), _) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..previous {
                    state = exchange(&state, &mut budget);
                }
            })
        });
        let ((_, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| exchange(&state, &mut budget))
        });
        (work, persistent, total)
    };
    let sizes = [1, 16, 64, 256];
    for samples in [sizes.map(|n| run(n, 1)), sizes.map(|n| run(1, n as usize))] {
        for pair in samples.windows(2) {
            assert!(
                pair[1].0 <= 2 * pair[0].0 && pair[1].1 <= 2 * pair[0].1,
                "an opening walked unrelated inputs or earlier openings: {samples:?}"
            );
        }
        for (n, (_, _, total)) in sizes.into_iter().zip(samples) {
            assert!(
                total <= samples[0].2 * n as usize * 2,
                "repeated openings: {samples:?}"
            );
        }
    }
}
