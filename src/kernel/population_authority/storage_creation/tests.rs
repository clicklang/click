use super::*;
use crate::kernel::prelude::*;
use crate::kernel::{
    CompareRelation, MachineBinaryOp, MachineIntegerType, MachineOperandView, OverflowOperation,
};

/// An `int32` count literal.
fn count_word(bits: u32) -> StoredMachineTerm {
    StoredMachineTerm::from(bits)
}

/// An `int32` count variable.
fn count_variable(id: u64) -> StoredMachineTerm {
    StoredMachineTerm::variable(MachineIntegerType::Int32, Variable(id))
}

/// `left + right` at `int32`, folded as the ledger forms a count.
fn count_sum(left: &StoredMachineTerm, right: &StoredMachineTerm) -> StoredMachineTerm {
    StoredMachineTerm::from_root(KernelTerm::machine_binary_folded(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        [left.operand_view(), right.operand_view()],
    ))
    .expect("an int32 count")
}

/// A signed `int32` comparison of two counts.
fn count_compare(
    relation: CompareRelation,
    left: &StoredMachineTerm,
    right: &StoredMachineTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::word32_compare_views(
        MachineIntegerType::Int32,
        relation,
        [left.operand_view(), right.operand_view()],
    )
}

/// Whether `left + right` overflows `int32`.
fn count_add_overflows(left: &StoredMachineTerm, right: &StoredMachineTerm) -> StoredConditionTerm {
    StoredConditionTerm::machine_overflows_views(
        MachineIntegerType::Int32,
        OverflowOperation::Add,
        [left.operand_view(), right.operand_view()],
    )
}

fn pending_malloc(state: &ExecutionState) -> ExecutionState {
    let paths = execute_execution_statement_paths(
        state,
        &program_heap_allocate("p", 16),
        &PureFactContext::new(),
        ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
        &mut ExecutionBudget::default(),
    )
    .expect("actual malloc statement executes");
    let [
        StatementExecutionPath {
            outcome: StatementOutcome::Normal(pending),
            ..
        },
    ] = paths.as_slice()
    else {
        panic!("expected one pending allocation path");
    };
    *pending.clone()
}

fn resolved_malloc(pending: &ExecutionState, success: bool) -> ExecutionState {
    let local_native_output_27 = pending.locals().get_native("p");
    let Some(ProgramValue::Pointer(pointer)) = local_native_output_27.as_deref() else {
        panic!("pending allocation has a result pointer");
    };
    let assumptions = PureFactContext::new().assume_proposition(Proposition::condition_is(
        StoredConditionTerm::address_equal(&pointer.address().clone(), &Address::null()),
        !success,
    ));
    crate::kernel::resolve_pending_heap_allocations(pending, &assumptions)
}

#[test]
fn only_successful_real_malloc_records_creation() {
    let entry = ExecutionState::new()
        .with_local(
            "p",
            crate::kernel::test_terms::int32_pointer(Address::null()),
        )
        .with_population_creation_tracking();
    let pending = pending_malloc(&entry);
    let local_native_output_43 = pending.locals().get_native("p");
    let Some(ProgramValue::Pointer(pending_pointer)) = local_native_output_43.as_deref() else {
        unreachable!();
    };
    assert!(!pending.population_storage_created_here(pending_pointer));

    let failed = resolved_malloc(&pending, false);
    let local_native_output_49 = failed.locals().get_native("p");
    let Some(ProgramValue::Pointer(failed_pointer)) = local_native_output_49.as_deref() else {
        unreachable!();
    };
    assert!(!failed.population_storage_created_here(failed_pointer));

    let succeeded = resolved_malloc(&pending, true);
    let local_native_output_55 = succeeded.locals().get_native("p");
    let Some(ProgramValue::Pointer(created)) = local_native_output_55.as_deref() else {
        unreachable!();
    };
    assert!(succeeded.population_storage_created_here(created));
    assert!(!entry.population_storage_created_here(created));
    assert!(!succeeded.population_storage_created_here(&created.address().offset_by_bytes(4)));
    assert_eq!(
        succeeded
            .clone()
            .with_population_creation_tracking()
            .population_effects
            .creation,
        succeeded.population_effects.creation,
        "opt-in cannot reset a live creation ledger"
    );

    let imported = ExecutionState::new()
        .with_population_creation_tracking()
        .with_memory(
            SymbolicMemory::new()
                .with_heap_allocation_claim(created.address().clone(), AllocationSize::int32(16))
                .expect("assumed allocation claim"),
        );
    assert!(!imported.population_storage_created_here(created));

    let helper = program_function(
        ProgramType::Void,
        "helper",
        vec![program_parameter("q", ProgramType::Int32.ptr())],
        program_return(program_void_value()),
    );
    let callee = bind_program_function_arguments(
        &succeeded,
        &helper,
        &[crate::kernel::test_terms::int32_pointer(
            created.address().clone(),
        )],
    )
    .expect("bind actual helper environment");
    let local_native_output_92 = callee.locals().get_native("q");
    let Some(ProgramValue::Pointer(copied)) = local_native_output_92.as_deref() else {
        unreachable!();
    };
    assert!(!callee.population_storage_created_here(copied));
    let returned = callee
        .population_effects
        .creation
        .as_ref()
        .expect("callee ledger")
        .return_to(
            succeeded
                .population_effects
                .creation
                .as_ref()
                .expect("caller ledger"),
        );
    let mut resumed = succeeded.clone();
    Arc::make_mut(&mut resumed.population_effects).creation = Some(returned);
    assert!(resumed.population_storage_created_here(created));
    assert_ne!(
        resumed.population_effects.creation, succeeded.population_effects.creation,
        "a call return advances invocation identity even when its ownership is unchanged"
    );
    assert_eq!(
        resumed
            .population_effects
            .creation
            .as_ref()
            .unwrap()
            .created_here(&created.base),
        succeeded
            .population_effects
            .creation
            .as_ref()
            .unwrap()
            .created_here(&created.base),
        "the new identity preserves the caller's creation right"
    );

    let freed = execute_execution_statement_paths(
        &succeeded,
        &program_heap_free(crate::kernel::program_expression::variable("p")),
        &PureFactContext::new(),
        ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
        &mut ExecutionBudget::default(),
    )
    .expect("free executes");
    let [
        StatementExecutionPath {
            outcome: StatementOutcome::Normal(after_free),
            ..
        },
    ] = freed.as_slice()
    else {
        panic!("free should consume allocation and storage");
    };
    assert!(!after_free.population_storage_created_here(created));

    let untracked = resolved_malloc(
        &pending_malloc(&ExecutionState::new().with_local(
            "p",
            crate::kernel::test_terms::int32_pointer(Address::null()),
        )),
        true,
    );
    assert!(untracked.population_effects.creation.is_none());
}

#[test]
fn caller_pending_malloc_resolved_in_helper_keeps_caller_origin() {
    let caller = ExecutionState::new()
        .with_local(
            "p",
            crate::kernel::test_terms::int32_pointer(Address::null()),
        )
        .with_population_creation_tracking();
    let pending = pending_malloc(&caller);
    let local_native_output_163 = pending.locals().get_native("p");
    let Some(ProgramValue::Pointer(pending_pointer)) = local_native_output_163.as_deref() else {
        unreachable!();
    };
    let helper = program_function(
        ProgramType::Int32,
        "resolve_in_helper",
        vec![program_parameter("q", ProgramType::Int32.ptr())],
        program_if(
            crate::kernel::program_expression::variable("q"),
            program_return(crate::kernel::program_expression::int32_literal(1)),
            program_return(crate::kernel::program_expression::int32_literal(0)),
        ),
    );
    let callee = bind_program_function_arguments(
        &pending,
        &helper,
        &[crate::kernel::test_terms::int32_pointer(
            pending_pointer.address().clone(),
        )],
    )
    .expect("bind actual helper environment");
    let paths = execute_execution_statement_paths(
        &callee,
        helper.body(),
        &PureFactContext::new(),
        ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
        &mut ExecutionBudget::default(),
    )
    .expect("helper decides caller's pending malloc result");
    assert_eq!(paths.len(), 2);
    let mut saw_success = false;
    let mut saw_failure = false;
    for path in paths {
        let StatementOutcome::Return { value, state } = path.outcome else {
            panic!("helper must return from both branches");
        };
        let local_native_output_197 = state.locals().get_native("q");
        let Some(ProgramValue::Pointer(pointer)) = local_native_output_197.as_deref() else {
            panic!("helper retains its resolved parameter");
        };
        assert!(!state.memory().has_pending_heap_allocation());
        assert!(!state.population_storage_created_here(pointer));

        let mut resumed = pending.clone().with_memory(state.memory().clone());
        resumed.restore_population_creation_after_call(
            pending.population_effects.creation.as_ref(),
            state.population_effects.creation.as_ref(),
        );
        if pointer.address() == &Address::null() {
            saw_failure = true;
            assert_eq!(
                *value.native(),
                crate::kernel::test_terms::int32_literal_value(0)
            );
            assert!(!resumed.population_storage_created_here(pointer));
        } else {
            saw_success = true;
            assert_eq!(
                *value.native(),
                crate::kernel::test_terms::int32_literal_value(1)
            );
            assert!(matches!(pointer.base, AddressBase::Heap(_)));
            assert!(resumed.population_storage_created_here(pointer));
        }
    }
    assert!(saw_success && saw_failure);
}

#[test]
fn actual_stack_declaration_grants_one_lifetime_creation_event() {
    let entry = ExecutionState::new().with_population_creation_tracking();
    let paths = execute_execution_statement_paths(
        &entry,
        &program_declare("x", ProgramType::Int32),
        &PureFactContext::new(),
        ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
        &mut ExecutionBudget::default(),
    )
    .expect("declaration executes");
    let [
        StatementExecutionPath {
            outcome: StatementOutcome::Normal(declared),
            ..
        },
    ] = paths.as_slice()
    else {
        panic!("one declaration path");
    };
    let slot = declared.locals().slot("x").expect("declared slot").clone();
    assert!(declared.population_storage_created_here(&slot));
    assert!(!entry.population_storage_created_here(&slot));
    assert!(!declared.population_storage_created_here(&slot.offset_by_bytes(1)));

    let ended = crate::kernel::eval::end_scope_automatic_lifetimes(
        declared,
        &[("x".to_owned()).into()],
        &crate::kernel::PureFactContext::default(),
    )
    .expect("scope exit");
    assert!(!ended.population_storage_created_here(&slot));
    let second = execute_execution_statement_paths(
        &ended,
        &program_declare("x", ProgramType::Int32),
        &PureFactContext::new(),
        ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
        &mut ExecutionBudget::default(),
    )
    .expect("re-enter declaration");
    let [
        StatementExecutionPath {
            outcome: StatementOutcome::Normal(second),
            ..
        },
    ] = second.as_slice()
    else {
        panic!("one re-entry path");
    };
    let second_slot = second.locals().slot("x").expect("new slot");
    assert_ne!(slot.base, second_slot.base);
    assert!(second.population_storage_created_here(second_slot));
    assert!(!second.population_storage_created_here(&slot));
}

#[test]
fn member_history_blocks_late_establishment_after_transfer_and_return() {
    let block = AddressBase::Heap(940_100);
    let caller = CreationEvents::new().created(block.clone());
    let moved = caller.member_created(&block, "reference");
    let helper = moved.enter_call();
    assert_eq!(
        helper.establish(&block, "reference"),
        Err(CreationRefusal::NotCreationEnvironment),
    );
    let resumed = helper.return_to(&caller);
    assert_eq!(
        resumed.establish(&block, "reference"),
        Err(CreationRefusal::MembersAlreadyExisted),
    );
    let established_other = resumed
        .establish(&block, "other")
        .expect("unrelated family remains pristine");
    assert_eq!(
        established_other.establish(&block, "other"),
        Err(CreationRefusal::AlreadyEstablished),
    );
    assert_eq!(
        established_other.retired(&block),
        Err(CreationRefusal::OutstandingAuthority),
    );
    let retired_other = established_other
        .retire_authority(&block, "other")
        .expect("zero-member authority retires");
    let ended = retired_other.retired(&block).expect("empty lifetime ends");
    assert_eq!(
        ended.establish(&block, "other"),
        Err(CreationRefusal::NotCreationEnvironment),
    );
}

#[test]
fn pending_member_history_follows_actual_malloc_result() {
    let pending = AddressBase::Symbolic(Variable(940_101));
    let live = AddressBase::Heap(940_102);
    let caller = CreationEvents::new()
        .pending_creation(pending.clone())
        .member_created(&pending, "reference");
    let helper = caller.enter_call();
    let decided = helper.resolve_pending(&pending, Some(live.clone()));
    let resumed = decided.return_to(&caller);
    assert_eq!(
        resumed.establish(&live, "reference"),
        Err(CreationRefusal::MembersAlreadyExisted),
    );
    assert!(resumed.establish(&live, "other").is_ok());
}

#[test]
fn storage_cannot_expire_with_outstanding_population_authority() {
    let block = AddressBase::Heap(940_103);
    let created = CreationEvents::new().created(block.clone());
    let established = created
        .establish(&block, "reference")
        .expect("creation environment establishes empty population");
    assert_eq!(
        established.retirement_refusal(&block),
        Some(CreationRefusal::OutstandingAuthority)
    );
    assert_eq!(
        established.retired(&block),
        Err(CreationRefusal::OutstandingAuthority)
    );
    let retired = established
        .retire_authority(&block, "reference")
        .expect("zero-member authority retires")
        .retired(&block)
        .expect("empty storage lifetime retires");
    assert!(!retired.created_here(&block));
}

#[test]
fn repeated_entry_recheck_reuses_the_same_creation_environment() {
    let caller = CreationEvents::new();
    let first = caller.enter_call();
    assert_eq!(first, caller.enter_call());
    assert_ne!(first, caller);
    let advanced = caller.created(AddressBase::Heap(940_104));
    assert_ne!(first, advanced.enter_call());
}

#[test]
fn rechecking_storage_creation_events_reuses_exact_successor_roots() {
    let live = AddressBase::Heap(940_107);
    let start = CreationEvents::new();
    assert_eq!(start.created(live.clone()), start.created(live));

    let pending = AddressBase::Symbolic(Variable(940_108));
    let first = start.pending_creation(pending.clone());
    assert_eq!(first, start.pending_creation(pending.clone()));
    let resolved = first.resolve_pending(&pending, Some(AddressBase::Heap(940_109)));
    assert_eq!(
        resolved,
        first.resolve_pending(&pending, Some(AddressBase::Heap(940_109)))
    );
}

fn member_description(block: AddressBase) -> ResourceDescription {
    ResourceDescription::new(
        "reference".into(),
        vec![
            crate::kernel::test_terms::int32_pointer(Address::new(
                block,
                AddressOffset::constant(0),
            ))
            .into(),
        ]
        .into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    )
}

#[test]
fn opaque_helper_import_has_no_count_and_checks_each_member_exchange() {
    let description = ResourceDescription::new(
        "reference".into(),
        vec![
            crate::kernel::test_terms::int32_pointer(Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(940_110)),
            ))
            .into(),
        ]
        .into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    let entry = CreationEvents::new()
        .import_opaque_contract_population(&description, 1)
        .unwrap();
    assert!(entry.owns_population_authority(&description));
    assert!(entry.owns_population_member(&description));
    let proof_entry = entry.enter_proof_entry();
    assert!(proof_entry.owns_population_authority(&description));
    assert_eq!(proof_entry, entry.enter_proof_entry());
    let nested_call = proof_entry.enter_call();
    assert!(!nested_call.owns_population_authority(&description));
    assert!(!nested_call.owns_population_member(&description));
    assert_eq!(
        entry.observe(&AddressBase::ExternalArgument, "reference"),
        Err(CreationRefusal::UnknownTotal)
    );
    let (retained, _) = entry
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, true)
        .expect("retain may add one member while already holding a member");
    assert!(retained.born_imported_member_since(&entry, &description));
    assert!(retained.observe_symbolic(&description).is_none());
    let (retained_twice, _) = retained
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, true)
        .expect("each checked birth adds another held member");
    assert!(retained_twice.born_imported_member_since(&retained, &description));
    assert!(retained_twice.observe_symbolic(&description).is_none());
    assert_eq!(
        retained_twice.observe(&AddressBase::ExternalArgument, "reference"),
        Err(CreationRefusal::UnknownTotal)
    );
    let (restored, _) = retained
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    assert!(restored.owns_population_member(&description));
    assert_eq!(
        restored.imported_member_delta_since_entry(&description),
        None
    );
    let two = CreationEvents::new()
        .import_opaque_contract_population(&description, 2)
        .unwrap();
    let (one, _) = two
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    assert!(one.spent_imported_member_since(&two, &description));
    assert!(one.owns_population_member(&description));
    let (none, _) = one
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .expect("the second explicitly held fragment can also be spent");
    assert!(!none.owns_population_member(&description));
    assert!(matches!(
        none.checked_member_exchange(&AddressBase::ExternalArgument, &description, false),
        Err(CreationRefusal::MissingMembers)
    ));
    let empty = CreationEvents::new()
        .import_opaque_contract_population(&description, 0)
        .unwrap();
    let (born, _) = empty
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, true)
        .expect("an opaque helper can birth its exact member once");
    assert!(born.born_imported_member_since(&empty, &description));
    assert!(born.owns_population_member(&description));
    let (born_twice, _) = born
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, true)
        .expect("repeated checked births preserve numeric fragment custody");
    assert!(born_twice.born_imported_member_since(&born, &description));
    assert!(born_twice.observe_symbolic(&description).is_none());
    let (spent, _) = entry
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .expect("an opaque helper can spend its exact imported member once");
    assert!(spent.spent_imported_member_since(&entry, &description));
    assert!(!spent.owns_population_member(&description));
    assert!(matches!(
        spent.checked_member_exchange(&AddressBase::ExternalArgument, &description, false),
        Err(CreationRefusal::MissingMembers)
    ));
    let other = ResourceDescription::new(
        "reference".into(),
        vec![
            crate::kernel::test_terms::int32_pointer(Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(940_111)),
            ))
            .into(),
        ]
        .into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    let both = entry.import_opaque_contract_population(&other, 1).unwrap();
    assert!(both.owns_population_authority(&description));
    assert!(both.owns_population_member(&other));
    let (spent_first, _) = both
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    assert!(!spent_first.owns_population_member(&description));
    assert!(spent_first.owns_population_member(&other));
    assert!(!spent_first.spent_imported_member_since(&both, &other));
    let (spent_second, _) = spent_first
        .checked_member_exchange(&AddressBase::ExternalArgument, &other, false)
        .unwrap();
    assert!(spent_second.spent_imported_member_since(&spent_first, &other));
    assert!(!spent_second.spent_imported_member_since(&spent_first, &description));
    assert_eq!(
        both.import_opaque_contract_population(&description, 0),
        Err(CreationRefusal::OpaqueImportConflict)
    );

    let authority = ResourceFact::own(Resource::PopulationAuthority(description.clone()));
    let member = ResourceFact::own(Resource::Composite {
        name: "reference".into(),
        arguments: description.arguments().to_vec().into(),
    });
    let state = ExecutionState::new()
        .with_population_creation_tracking()
        .with_resource_context(
            ResourceContext::new().unchecked_with_facts([authority.clone(), member]),
        );
    assert!(!state.recognizes_population_authority(&description));
    let imported = state.import_opaque_population(&authority, 1).unwrap();
    assert!(imported.recognizes_population_authority(&description));
    assert!(
        imported
            .population_effects
            .creation
            .as_ref()
            .unwrap()
            .observe_symbolic(&description)
            .is_some()
    );
}

#[test]
fn observable_unary_import_preserves_arbitrary_count_and_current_custody() {
    let description = member_description(AddressBase::ExternalArgument);
    let source = CreationEvents::new();
    let entry = source
        .import_observable_contract_population(&description, 1)
        .unwrap();
    let count = entry.observe_symbolic(&description).unwrap();
    assert!(
        count
            .written_entry_count()
            .operand_view()
            .variable()
            .is_some()
    );
    assert_eq!(count.entry_owned_members, 1);
    assert_eq!(
        entry
            .import_observable_contract_population(&description, 1)
            .unwrap(),
        entry
    );
    let repeated = source
        .import_observable_contract_population(&description, 1)
        .unwrap();
    assert_eq!(
        repeated
            .observe_symbolic(&description)
            .unwrap()
            .written_entry_count(),
        count.written_entry_count()
    );
    let helper = entry.enter_call();
    let held = entry
        .transfer_call_fact(&entry, &helper, &description, true)
        .unwrap();
    assert!(held.observe_symbolic(&description).is_none());
    let held = held
        .transfer_call_fact(&entry, &helper, &description, false)
        .unwrap()
        .return_to(&helper);
    let (spent, _) = held
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    let after = spent.observe_symbolic(&description).unwrap();
    assert_eq!(after.written_entry_count(), count.written_entry_count());
    assert_eq!(after.delta, -1);
}

#[test]
fn opaque_numeric_batch_composes_with_units_without_fabricating_custody() {
    let description = member_description(AddressBase::ExternalArgument);
    let entry = CreationEvents::new()
        .import_observable_contract_population(&description, 0)
        .unwrap();
    let initial = entry.observe_symbolic(&description).unwrap();
    let empty = PureFactContext::new().assume_condition_field(
        count_compare(
            CompareRelation::Equal,
            initial.written_entry_count(),
            &count_word(0),
        ),
        true,
    );
    let exchange = |state: &CreationEvents, produce, amount, facts: &PureFactContext| {
        state.checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            produce,
            count_word(amount).operand_view(),
            facts,
        )
    };
    assert!(matches!(
        exchange(&entry, true, 2, &PureFactContext::new()),
        Err(CreationRefusal::InvalidQuantity)
    ));
    let two = exchange(&entry, true, 2, &empty).unwrap().0;
    assert_eq!(two.observe_symbolic(&description).unwrap().delta, 2);
    assert_eq!(
        two.observe_symbolic(&description)
            .unwrap()
            .written_entry_count(),
        initial.written_entry_count()
    );
    let one = exchange(&two, false, 1, &empty).unwrap().0;
    assert_eq!(one.observe_symbolic(&description).unwrap().delta, 1);
    assert!(matches!(
        exchange(&one, false, 2, &empty),
        Err(CreationRefusal::MissingMembers)
    ));
    let none = exchange(&one, false, 1, &empty).unwrap().0;
    assert!(!none.owns_population_member(&description));
    let zero = exchange(&none, true, 0, &empty).unwrap().0;
    assert_eq!(zero.observe_symbolic(&description).unwrap().delta, 0);
    assert!(!zero.owns_population_member(&description));
    let zero = exchange(&zero, false, 0, &empty).unwrap().0;
    assert!(!zero.owns_population_member(&description));
    let max = exchange(&entry, true, i32::MAX as u32, &empty).unwrap().0;
    assert!(matches!(
        exchange(&max, true, 2, &empty),
        Err(CreationRefusal::InvalidQuantity)
    ));
    let literal_empty = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 0, Some(count_word(0)), None, None)
        .unwrap();
    let literal_two = exchange(&literal_empty, true, 2, &PureFactContext::new())
        .unwrap()
        .0;
    let literal_one = exchange(&literal_two, false, 1, &PureFactContext::new())
        .unwrap()
        .0;
    assert_eq!(literal_one.observe_symbolic(&description).unwrap().delta, 1);
    let helper = entry.enter_call();
    let lent = two
        .transfer_call_fact(&entry, &helper, &description, true)
        .unwrap();
    // A caller that lent its authority cannot perform even a zero exchange.
    assert!(matches!(
        exchange(&lent, true, 0, &empty),
        Err(CreationRefusal::MissingAuthority)
    ));
}

#[test]
fn field_quantity_moves_and_consumes_only_the_owned_numerical_batch() {
    let description = member_description(AddressBase::ExternalArgument);
    let quantity = count_variable(940_140);
    let facts = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::Equal, &quantity, &count_word(2)),
        true,
    );
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 2, Some(count_word(2)), None, None)
        .unwrap();
    let child = entry.enter_call();
    assert_eq!(
        child
            .transfer_call_fact_quantity(
                &entry,
                &child,
                &description,
                false,
                quantity.operand_view(),
                &PureFactContext::new()
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers,
    );
    let wrong = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::Equal, &quantity, &count_word(3)),
        true,
    );
    assert_eq!(
        child
            .transfer_call_fact_quantity(
                &entry,
                &child,
                &description,
                false,
                quantity.operand_view(),
                &wrong
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers,
    );
    // Transfer custody separately from authority; equality grants neither.
    let members = child
        .transfer_call_fact_quantity(
            &entry,
            &child,
            &description,
            false,
            quantity.operand_view(),
            &facts,
        )
        .unwrap();
    assert!(members.owns_population_member(&description));
    assert!(!members.owns_population_authority(&description));
    assert_eq!(
        members
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &description,
                false,
                quantity.operand_view(),
                &facts
            )
            .unwrap_err(),
        CreationRefusal::MissingAuthority,
    );
    assert_eq!(
        members
            .transfer_call_fact_quantity(
                &entry,
                &child,
                &description,
                false,
                quantity.operand_view(),
                &facts
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers,
    );
    let both = members
        .transfer_call_fact(&entry, &child, &description, true)
        .unwrap();
    let spent = both
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            false,
            quantity.operand_view(),
            &facts,
        )
        .unwrap()
        .0;
    assert!(!spent.owns_population_member(&description));
    assert_eq!(spent.observe_symbolic(&description).unwrap().delta, -2);
    assert_eq!(
        spent
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &description,
                false,
                quantity.operand_view(),
                &facts
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers,
    );
    let retired = spent
        .checked_retire_imported(&description, &facts)
        .unwrap()
        .0;
    let returned = retired.finish_call(&entry).unwrap();
    assert!(!returned.owns_population_authority(&description));
    assert!(!returned.owns_population_member(&description));
}

#[test]
fn field_quantity_cannot_spend_a_global_count_without_member_custody() {
    let description = member_description(AddressBase::ExternalArgument);
    let quantity = count_variable(940_141);
    let facts = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::Equal, &quantity, &count_word(2)),
        true,
    );
    let authority_only = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 0, Some(count_word(2)), None, None)
        .unwrap();
    assert_eq!(
        authority_only
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &description,
                false,
                quantity.operand_view(),
                &facts
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers,
    );
    let child = authority_only.enter_call();
    assert_eq!(
        child
            .transfer_call_fact_quantity(
                &authority_only,
                &child,
                &description,
                false,
                quantity.operand_view(),
                &facts
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers,
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn field_quantity_batch_work_ignores_quantity_and_unrelated_facts() {
    let description = member_description(AddressBase::ExternalArgument);
    let quantity = count_variable(940_142);
    let mut work = Vec::new();
    for (amount, unrelated) in [(2, 0), (64, 32), (1024, 256), (65536, 1024)] {
        let entry = CreationEvents::new()
            .import_opaque_contract_population_inner(
                &description,
                amount,
                Some(count_word(amount)),
                None,
                None,
            )
            .unwrap();
        let mut facts = PureFactContext::new();
        for index in 0..unrelated {
            facts = facts.assume_condition_field(
                count_compare(
                    CompareRelation::Equal,
                    &count_variable(950_000 + index),
                    &count_word(index as u32),
                ),
                true,
            );
        }
        facts = facts.assume_condition_field(
            count_compare(CompareRelation::Equal, &quantity, &count_word(amount)),
            true,
        );
        let (returned, measured) = crate::instrumentation::measure_deterministic_work(|| {
            let child = entry.enter_call();
            let both = child
                .transfer_call_fact(&entry, &child, &description, true)
                .unwrap()
                .transfer_call_fact_quantity(
                    &entry,
                    &child,
                    &description,
                    false,
                    quantity.operand_view(),
                    &facts,
                )
                .unwrap();
            let spent = both
                .checked_member_exchange_quantity(
                    &AddressBase::ExternalArgument,
                    &description,
                    false,
                    quantity.operand_view(),
                    &facts,
                )
                .unwrap()
                .0;
            spent
                .checked_retire_imported(&description, &facts)
                .unwrap()
                .0
                .finish_call(&entry)
                .unwrap()
        });
        assert!(!returned.owns_population_member(&description));
        work.push(measured);
    }
    assert!(work[3] <= work[0] * 2 + 32, "{work:?}");
}

#[test]
fn opaque_symbolic_batch_has_one_checked_exchange_and_current_custody() {
    let description = member_description(AddressBase::ExternalArgument);
    // Keep this a genuinely symbolic batch: fixed numerical batches now
    // compose with unit exchanges, covered by the separate numerical test.
    let quantity = count_variable(940_120);
    let assumptions = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::GreaterEqual, &quantity, &count_word(0)),
        true,
    );
    let held = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            0,
            Some(quantity.clone()),
            Some(quantity.clone()),
            None,
        )
        .unwrap();
    assert!(held.owns_population_member(&description));
    assert!(matches!(
        held.checked_member_exchange(&AddressBase::ExternalArgument, &description, true),
        Err(CreationRefusal::InvalidQuantity)
    ));
    let (spent, _) = held
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap();
    assert!(!spent.owns_population_member(&description));
    assert!(matches!(
        spent.checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        ),
        Err(CreationRefusal::InvalidQuantity)
    ));

    let empty = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 0, Some(count_word(0)), None, None)
        .unwrap();
    let (born, _) = empty
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            true,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap();
    assert!(born.owns_population_member(&description));
    assert!(matches!(
        born.checked_member_exchange(&AddressBase::ExternalArgument, &description, false),
        Err(CreationRefusal::MissingMembers)
    ));
}

#[test]
fn opaque_symbolic_batch_call_custody_roundtrips_independently_of_authority() {
    let description = member_description(AddressBase::ExternalArgument);
    let quantity = count_variable(940_130);
    let assumptions = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::GreaterEqual, &quantity, &count_word(0)),
        true,
    );
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            0,
            Some(quantity.clone()),
            Some(quantity.clone()),
            None,
        )
        .unwrap();
    let child = entry.enter_call();
    let zero_transfer = child
        .transfer_call_fact_quantity(
            &entry,
            &child,
            &description,
            false,
            count_word(0).operand_view(),
            &assumptions,
        )
        .unwrap();
    assert!(!zero_transfer.owns_population_member(&description));
    assert!(!zero_transfer.owns_population_authority(&description));
    assert!(
        zero_transfer
            .finish_call(&entry)
            .unwrap()
            .owns_population_member(&description)
    );
    let authority_only = child
        .transfer_call_fact(&entry, &child, &description, true)
        .unwrap();
    assert!(authority_only.owns_population_authority(&description));
    assert!(!authority_only.owns_population_member(&description));
    assert_eq!(
        authority_only
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &description,
                false,
                quantity.operand_view(),
                &assumptions,
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers
    );
    assert!(
        authority_only
            .return_to(&entry)
            .owns_population_member(&description)
    );
    let wrong = count_sum(&quantity, &count_word(1));
    assert_eq!(
        authority_only
            .transfer_call_fact_quantity(
                &entry,
                &child,
                &description,
                false,
                wrong.operand_view(),
                &assumptions,
            )
            .unwrap_err(),
        CreationRefusal::InvalidQuantity
    );
    let both = authority_only
        .transfer_call_fact_quantity(
            &entry,
            &child,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap();
    assert!(both.owns_population_member(&description));
    assert!(!both.return_to(&entry).owns_population_member(&description));
    assert_eq!(
        both.transfer_call_fact_quantity(
            &entry,
            &child,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap_err(),
        CreationRefusal::MissingMembers
    );
    let authority_returned = both
        .transfer_call_fact(&child, &entry, &description, true)
        .unwrap();
    assert!(matches!(
        authority_returned.finish_call(&entry),
        Err(CreationRefusal::OutstandingOwnership)
    ));
    let all_returned = authority_returned
        .transfer_call_fact_quantity(
            &child,
            &entry,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap()
        .finish_call(&entry)
        .unwrap();
    assert!(all_returned.owns_population_authority(&description));
    assert!(all_returned.owns_population_member(&description));
    assert_eq!(
        all_returned
            .observe_symbolic(&description)
            .unwrap()
            .written_entry_count(),
        &quantity
    );
    assert!(
        all_returned
            .imported_member_delta_since_entry(&description)
            .is_none()
    );
    // Moving only the batch also grants no authority to consume it.
    let child = all_returned.enter_call();
    let batch_only = child
        .transfer_call_fact_quantity(
            &all_returned,
            &child,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap();
    assert!(batch_only.owns_population_member(&description));
    assert!(!batch_only.owns_population_authority(&description));
    assert_eq!(
        batch_only
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &description,
                false,
                quantity.operand_view(),
                &assumptions,
            )
            .unwrap_err(),
        CreationRefusal::MissingAuthority
    );
}

#[test]
fn opaque_symbolic_birth_returns_exact_batch_without_moving_framed_population() {
    let description = member_description(AddressBase::ExternalArgument);
    let entry_count = count_variable(940_132);
    let quantity = count_variable(940_133);
    let assumptions = PureFactContext::new()
        .assume_condition_field(
            count_compare(CompareRelation::GreaterEqual, &quantity, &count_word(0)),
            true,
        )
        .assume_condition_field(count_add_overflows(&entry_count, &quantity), false);
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            0,
            Some(entry_count.clone()),
            None,
            None,
        )
        .unwrap();
    let child = entry.enter_call();
    let authorized = child
        .transfer_call_fact(&entry, &child, &description, true)
        .unwrap();
    let (born, _) = authorized
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            true,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap();
    assert!(born.owns_population_member(&description));
    let wrong = count_sum(&quantity, &count_word(1));
    assert_eq!(
        born.transfer_call_fact_quantity(
            &child,
            &entry,
            &description,
            false,
            wrong.operand_view(),
            &assumptions,
        )
        .unwrap_err(),
        CreationRefusal::InvalidQuantity
    );
    let returned = born
        .transfer_call_fact_quantity(
            &child,
            &entry,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap();
    assert!(!returned.owns_population_member(&description));
    assert!(
        returned
            .return_to(&entry)
            .owns_population_member(&description)
    );
    assert_eq!(
        returned
            .transfer_call_fact_quantity(
                &child,
                &entry,
                &description,
                false,
                quantity.operand_view(),
                &assumptions,
            )
            .unwrap_err(),
        CreationRefusal::MissingMembers
    );
    assert!(matches!(
        returned.finish_call(&entry),
        Err(CreationRefusal::OutstandingOwnership)
    ));
    let finished = returned
        .transfer_call_fact(&child, &entry, &description, true)
        .unwrap()
        .finish_call(&entry)
        .unwrap();
    assert!(finished.owns_population_member(&description));
    assert!(finished.owns_population_authority(&description));
    let observed = finished.observe_symbolic(&description).unwrap();
    assert_eq!(observed.written_entry_count(), &entry_count);
    assert_eq!(observed.symbolic_delta, Some((true, quantity)));
}

#[test]
fn independent_opaque_symbolic_populations_keep_their_own_counts_and_members() {
    let first = member_description(AddressBase::ExternalArgument);
    let second = ResourceDescription::new(
        "other_reference".into(),
        first.arguments().to_vec().into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    let first_quantity = count_word(3);
    let second_quantity = count_word(5);
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &first,
            0,
            Some(count_word(7)),
            Some(first_quantity.clone()),
            None,
        )
        .unwrap()
        .import_opaque_contract_population_inner(
            &second,
            0,
            Some(count_word(11)),
            Some(second_quantity.clone()),
            None,
        )
        .unwrap();
    let (spent, _) = entry
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &first,
            false,
            first_quantity.operand_view(),
            &PureFactContext::new(),
        )
        .unwrap();
    assert!(!spent.owns_population_member(&first));
    assert!(spent.owns_population_member(&second));
    assert_eq!(
        spent
            .observe_symbolic(&first)
            .unwrap()
            .written_entry_count()
            .as_const(),
        Some(7)
    );
    assert_eq!(
        spent
            .observe_symbolic(&second)
            .unwrap()
            .written_entry_count()
            .as_const(),
        Some(11)
    );
    assert!(spent.imported_member_delta_since_entry(&second).is_none());
    let (spent_both, _) = spent
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &second,
            false,
            second_quantity.operand_view(),
            &PureFactContext::new(),
        )
        .unwrap();
    assert_eq!(
        spent_both.imported_member_delta_since_entry(&first),
        Some((false, first_quantity))
    );
    assert_eq!(
        spent_both.imported_member_delta_since_entry(&second),
        Some((false, second_quantity))
    );
}

#[test]
fn two_authority_control_import_checks_each_custody_and_scope() {
    let pointer = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(940_112)),
    );
    let selected = ResourceFact::own(Resource::Composite {
        name: "control".into(),
        arguments: vec![crate::kernel::test_terms::int32_pointer(pointer.clone()).into()].into(),
    });
    let reference = ResourceSpec::composite(
        ResourceAccessMode::Own,
        "reference".into(),
        vec![crate::kernel::program_expression::variable("p")],
        vec![ProgramType::Int32.ptr()],
    );
    let authority = ResourceSpec::new(
        ResourceTerm::PopulationAuthority {
            population_arity: None,
            protected: Box::new(ResourceTypeSpec {
                resource: Box::new(reference),
                schema: ResourceFieldSchema::new(vec![]).unwrap(),
            }),
            state_source: ResourceStateSource::Current,
        },
        ResourceAccessMode::Own,
        ResourceQuantity::One,
        ResourceTransferRole::Consume,
        ResourceStateSource::Current,
    )
    .unwrap();
    let cell = SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        pointer: Box::new(SpecExpression::PointerOffset {
            pointer: Box::new(SpecExpression::ProgramExpression(
                crate::kernel::program_expression::variable("p"),
            )),
            elements: Box::new(SpecExpression::value(int32(0))),
            byte_width: 4,
        }),
        value_type: ProgramType::Int32,
        exact: false,
    };
    let count = SpecExpression::CountedResourceCount {
        name: "reference".into(),
        arguments: vec![Some(SpecExpression::ProgramExpression(
            crate::kernel::program_expression::variable("p"),
        ))],
    };
    let mut definition = CompositeResourceDefinition::new(
        "control",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![
            ResourceSpec::owned_memory(MemorySegment::new(
                crate::kernel::program_expression::variable("p"),
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(1),
            )),
            authority,
        ],
        vec![SpecProposition::Comparison {
            left: cell,
            operator: ComparisonOperator::Equal,
            right: count,
        }],
    );
    let state = ExecutionState::new()
        .with_population_creation_tracking()
        .with_resource_context(ResourceContext::new().unchecked_with_fact(selected.clone()));
    let entry = state.population_effects.creation.as_ref().unwrap();
    let wildcard = ResourceSpec::new(
        ResourceTerm::PopulationAuthority {
            population_arity: Some(2),
            protected: Box::new(ResourceTypeSpec {
                resource: Box::new(ResourceSpec::composite(
                    ResourceAccessMode::Own,
                    "item".into(),
                    vec![crate::kernel::program_expression::variable("p")],
                    vec![ProgramType::Int32.ptr()],
                )),
                schema: ResourceFieldSchema::new(vec![]).unwrap(),
            }),
            state_source: ResourceStateSource::Current,
        },
        ResourceAccessMode::Own,
        ResourceQuantity::One,
        ResourceTransferRole::Consume,
        ResourceStateSource::Current,
    )
    .unwrap();
    definition.contains.push(wildcard);
    let imported = entry
        .import_checked_control_wrapper(&state, &selected, &definition, &PureFactContext::new())
        .unwrap();
    let components = state
        .checked_authority_wrapper_import_components(
            &selected,
            &definition,
            &PureFactContext::new(),
        )
        .unwrap();
    assert_eq!(components.len(), 2);
    assert!(components[0].1.is_some());
    assert!(components[1].1.is_none());
    for (description, _) in &components {
        assert!(imported.owns_population_authority(description));
        assert!(imported.observe_symbolic(description).is_some());
        assert!(!imported.checked_empty_population(description));
        assert!(
            imported
                .checked_establish(&AddressBase::ExternalArgument, description)
                .is_err()
        );
    }
    let mut current = state.clone();
    Arc::make_mut(&mut current.population_effects).creation = Some(imported.clone());
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    assert!(
        current
            .checked_authority_wrapper_body(&selected, &definition, &PureFactContext::new())
            .is_ok()
    );
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    let callee = imported.enter_call();
    let handed_off = imported
        .transfer_call_fact(&imported, &callee, &components[0].0, true)
        .unwrap();
    let mut partial = state.clone();
    Arc::make_mut(&mut partial.population_effects).creation = Some(handed_off);
    assert!(
        partial
            .checked_authority_wrapper_body(&selected, &definition, &PureFactContext::new())
            .is_err()
    );
    // A selected wildcard member is authenticated against both the exact
    // input custody and the contained scope; its total remains arbitrary.
    let scope = components
        .iter()
        .find(|(scope, _)| scope.population_arity().is_some())
        .unwrap()
        .0
        .clone();
    let member = ResourceDescription::new(
        scope.family().into(),
        vec![
            scope
                .arguments()
                .get(0)
                .expect("argument index")
                .into_native(),
            int32(7).into(),
        ]
        .into(),
        scope.schema().clone(),
    );
    let fact = ResourceFact::own(Resource::Composite {
        name: member.family().into(),
        arguments: member.arguments().to_vec().into(),
    });
    let selected_state = state
        .clone()
        .with_resource_context(state.resources().clone().unchecked_with_fact(fact.clone()));
    let members = BTreeMap::from([(scope.clone(), vec![fact.clone()])]);
    let selected_import = entry
        .import_checked_control_wrapper_with_members(
            &selected_state,
            &selected,
            &definition,
            &PureFactContext::new(),
            &members,
        )
        .unwrap();
    assert!(selected_import.owns_imported_population_member(&member));
    assert_eq!(
        selected_import
            .observe_symbolic(&scope)
            .unwrap()
            .entry_owned_members,
        1
    );
    assert!(
        entry
            .import_checked_control_wrapper_with_members(
                &state,
                &selected,
                &definition,
                &PureFactContext::new(),
                &members,
            )
            .is_err(),
        "a supplied member map cannot invent ownership"
    );
    let duplicated = BTreeMap::from([(scope.clone(), vec![fact.clone(), fact])]);
    assert!(
        entry
            .import_checked_control_wrapper_with_members(
                &selected_state,
                &selected,
                &definition,
                &PureFactContext::new(),
                &duplicated,
            )
            .is_err()
    );
    let mut wrong_args = member.arguments().to_vec();
    wrong_args[0] = crate::kernel::test_terms::int32_pointer(Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::constant(912),
    ))
    .into();
    let wrong = ResourceFact::own(Resource::Composite {
        name: member.family().into(),
        arguments: wrong_args.into(),
    });
    let wrong_state = state
        .clone()
        .with_resource_context(state.resources().clone().unchecked_with_fact(wrong.clone()));
    assert!(
        entry
            .import_checked_control_wrapper_with_members(
                &wrong_state,
                &selected,
                &definition,
                &PureFactContext::new(),
                &BTreeMap::from([(scope, vec![wrong])]),
            )
            .is_err(),
        "an owned member of another pool cannot seed this scope"
    );

    definition.contains[2] = definition.contains[1].clone();
    assert!(
        entry
            .import_checked_control_wrapper(&state, &selected, &definition, &PureFactContext::new())
            .is_err()
    );
}

#[test]
fn checked_control_import_observes_only_its_exact_entry_population() {
    let pointer = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(940_112)),
    );
    let selected = ResourceFact::own(Resource::Composite {
        name: "control".into(),
        arguments: vec![crate::kernel::test_terms::int32_pointer(pointer.clone()).into()].into(),
    });
    let reference = ResourceSpec::composite(
        ResourceAccessMode::Own,
        "reference".into(),
        vec![crate::kernel::program_expression::variable("p")],
        vec![ProgramType::Int32.ptr()],
    );
    let authority = ResourceSpec::new(
        ResourceTerm::PopulationAuthority {
            population_arity: None,
            protected: Box::new(ResourceTypeSpec {
                resource: Box::new(reference),
                schema: ResourceFieldSchema::new(vec![]).unwrap(),
            }),
            state_source: ResourceStateSource::Current,
        },
        ResourceAccessMode::Own,
        ResourceQuantity::One,
        ResourceTransferRole::Consume,
        ResourceStateSource::Current,
    )
    .unwrap();
    let cell = SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        pointer: Box::new(SpecExpression::PointerOffset {
            pointer: Box::new(SpecExpression::ProgramExpression(
                crate::kernel::program_expression::variable("p"),
            )),
            elements: Box::new(SpecExpression::value(int32(0))),
            byte_width: 4,
        }),
        value_type: ProgramType::Int32,
        exact: false,
    };
    let count = SpecExpression::CountedResourceCount {
        name: "reference".into(),
        arguments: vec![Some(SpecExpression::ProgramExpression(
            crate::kernel::program_expression::variable("p"),
        ))],
    };
    let definition = CompositeResourceDefinition::new(
        "control",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![
            ResourceSpec::owned_memory(MemorySegment::new(
                crate::kernel::program_expression::variable("p"),
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(1),
            )),
            authority,
        ],
        vec![SpecProposition::Comparison {
            left: cell,
            operator: ComparisonOperator::Equal,
            right: count,
        }],
    );
    let state = ExecutionState::new()
        .with_population_creation_tracking()
        .with_resource_context(ResourceContext::new().unchecked_with_fact(selected.clone()));
    let entry = state.population_effects.creation.as_ref().unwrap();
    let imported = entry
        .import_checked_control_wrapper(&state, &selected, &definition, &PureFactContext::new())
        .expect("checked control body authenticates its entry count");
    let description = ResourceDescription::new(
        "reference".into(),
        vec![crate::kernel::test_terms::int32_pointer(pointer.clone()).into()].into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    let observed = imported.observe_symbolic(&description).unwrap();
    let wrong_population = ResourceDescription::new(
        "other_reference".into(),
        description.arguments().to_vec().into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    assert!(imported.observe_symbolic(&wrong_population).is_none());
    let member = ResourceFact::own(Resource::Composite {
        name: "reference".into(),
        arguments: description.arguments().to_vec().into(),
    });
    let retiring_state = state.clone().with_resource_context(
        ResourceContext::new().unchecked_with_facts([selected.clone(), member]),
    );
    let retiring_entry = retiring_state.population_effects.creation.as_ref().unwrap();
    let imported_with_member = retiring_entry
        .import_checked_control_wrapper(
            &retiring_state,
            &selected,
            &definition,
            &PureFactContext::new(),
        )
        .unwrap();
    let (spent, _) = imported_with_member
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    let retirement_assumptions =
        PureFactContext::new().assume_proposition(Proposition::condition_is(
            count_compare(
                CompareRelation::Equal,
                spent
                    .observe_symbolic(&description)
                    .unwrap()
                    .written_entry_count(),
                &count_word(1),
            ),
            true,
        ));
    assert!(
        spent
            .checked_retire_imported(&description, &PureFactContext::new())
            .is_err()
    );
    let (retired, _) = spent
        .checked_retire_imported(&description, &retirement_assumptions)
        .unwrap();
    assert!(!retired.owns_population_authority(&description));
    assert_eq!(observed.delta, 0);
    assert_eq!(observed.entry_owned_members, 0);
    assert!(
        observed
            .written_entry_count()
            .operand_view()
            .read_point()
            .is_some_and(|(_, loaded, _)| *loaded == pointer)
    );
    let count_expression = SpecExpression::CountedResourceCount {
        name: "reference".into(),
        arguments: vec![Some(SpecExpression::value(
            crate::kernel::test_terms::int32_pointer(pointer.clone()),
        ))],
    };
    let evaluate_count = |state: &ExecutionState| {
        crate::kernel::spec::evaluate_spec_expression_paths_with_bindings(
            state,
            &count_expression,
            &PureFactContext::new(),
            &BTreeMap::new(),
            &mut ExecutionBudget::default(),
        )
    };
    let mut folded = state.clone();
    Arc::make_mut(&mut folded.population_effects).creation = Some(imported.clone());
    let folded_paths = evaluate_count(&folded).expect("owned control opens for a count read");
    assert!(folded.resources().contains_exact_representation(&selected));
    assert_eq!(folded.resources().facts().len(), 1);
    // Repackaging an existing authority into a different ordinary control
    // retains the same count and custody. It grants no import or creator right.
    let mut replacement_definition = definition.clone();
    replacement_definition.name = "replacement".into();
    let replacement = ResourceFact::own(Resource::Composite {
        name: "replacement".into(),
        arguments: description.arguments().to_vec().into(),
    });
    let replacement_state = folded
        .clone()
        .with_resource_context(ResourceContext::new().unchecked_with_fact(replacement.clone()));
    let registered = replacement_state
        .with_checked_current_control_wrapper(
            &replacement,
            &replacement_definition,
            &PureFactContext::new(),
        )
        .unwrap();
    assert_eq!(
        evaluate_count(&registered).unwrap()[0].value,
        folded_paths[0].value
    );
    assert_eq!(
        registered
            .with_checked_current_control_wrapper(
                &replacement,
                &replacement_definition,
                &PureFactContext::new(),
            )
            .unwrap()
            .population_effects
            .creation,
        registered.population_effects.creation
    );
    assert!(
        folded
            .with_checked_current_control_wrapper(
                &replacement,
                &replacement_definition,
                &PureFactContext::new(),
            )
            .is_err(),
        "an unowned replacement cannot register count permission"
    );
    assert!(
        state
            .clone()
            .with_resource_context(replacement_state.resources().clone())
            .with_checked_current_control_wrapper(
                &replacement,
                &replacement_definition,
                &PureFactContext::new(),
            )
            .is_err(),
        "packaging cannot invent authority custody"
    );
    let absent_control = folded.clone().with_resource_context(ResourceContext::new());
    assert!(evaluate_count(&absent_control).is_err());
    let viewed_control = folded.clone().with_resource_context(
        ResourceContext::new().unchecked_with_fact(ResourceFact::View(selected.resource().clone())),
    );
    assert!(evaluate_count(&viewed_control).is_err());
    let unrelated_control = ResourceFact::own(Resource::Composite {
        name: "other_control".into(),
        arguments: wrong_population.arguments().to_vec().into(),
    });
    // A different definition cannot substitute for the authenticated head,
    // even when its C argument is identical.
    assert!(
        evaluate_count(
            &folded.clone().with_resource_context(
                ResourceContext::new().unchecked_with_fact(unrelated_control)
            )
        )
        .is_err()
    );
    let mut retired_control = folded.clone();
    Arc::make_mut(&mut retired_control.population_effects).creation = Some(retired.clone());
    assert_eq!(
        evaluate_count(&retired_control).unwrap()[0]
            .value
            .clone()
            .into_native(),
        crate::kernel::test_terms::int32_literal_value(0)
    );
    let mut nested_control = folded.clone();
    Arc::make_mut(&mut nested_control.population_effects).creation = Some(imported.enter_call());
    assert!(evaluate_count(&nested_control).is_err());
    let mut rechecked_control = folded.clone();
    Arc::make_mut(&mut rechecked_control.population_effects).creation =
        Some(imported.enter_proof_entry());
    assert_eq!(
        evaluate_count(&rechecked_control).unwrap()[0].value,
        folded_paths[0].value
    );
    let mut projected =
        state
            .clone()
            .with_resource_context(
                ResourceContext::new().unchecked_with_fact(ResourceFact::own(
                    Resource::PopulationAuthority(description.clone()),
                )),
            );
    Arc::make_mut(&mut projected.population_effects).creation = Some(imported.clone());
    let paths = evaluate_count(&projected).expect("checked import permits exact count");
    assert_eq!(paths[0].value, folded_paths[0].value);
    assert_eq!(paths.len(), 1);
    assert!(matches!(
        &paths[0].value,
        crate::kernel::ExecutionValue::Shared(_)
    ));
    assert!(matches!(
        paths[0].value.clone().into_native(),
        ProgramValue::Int32(word) if word.operand_view().written_read_parts().is_some()
    ));
    // A population entry in the ledger is insufficient without current
    // ownership. Preserve the same ledger while changing only custody.
    let absent = projected
        .clone()
        .with_resource_context(ResourceContext::new());
    assert!(evaluate_count(&absent).is_err());
    let unrelated =
        projected
            .clone()
            .with_resource_context(
                ResourceContext::new().unchecked_with_fact(ResourceFact::own(
                    Resource::PopulationAuthority(wrong_population.clone()),
                )),
            );
    assert!(evaluate_count(&unrelated).is_err());
    // Proof-entry rechecking retains the explicit import; an ordinary nested
    // invocation must receive authority through its checked call transfer.
    let mut rechecked = projected.clone();
    Arc::make_mut(&mut rechecked.population_effects).creation = Some(imported.enter_proof_entry());
    assert_eq!(evaluate_count(&rechecked).unwrap()[0].value, paths[0].value);
    let mut nested = projected.clone();
    Arc::make_mut(&mut nested.population_effects).creation = Some(imported.enter_call());
    assert!(evaluate_count(&nested).is_err());
    let mut retired_state = projected.clone();
    Arc::make_mut(&mut retired_state.population_effects).creation = Some(retired);
    assert_eq!(
        evaluate_count(&retired_state).unwrap()[0]
            .value
            .clone()
            .into_native(),
        crate::kernel::test_terms::int32_literal_value(0)
    );
    assert!(
        evaluate_count(&state).is_err(),
        "a folded wrapper alone cannot read count"
    );
    let (with_member, _) = imported
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, true)
        .unwrap();
    let born_count = with_member.observe_symbolic(&description).unwrap();
    assert_eq!(born_count.delta, 1);
    assert_eq!(born_count.entry_owned_members, 0);
    let (without_member, _) = with_member
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    assert_eq!(
        without_member.observe_symbolic(&description).unwrap().delta,
        0
    );
    let wrong = ResourceDescription::new(
        "reference".into(),
        vec![
            crate::kernel::test_terms::int32_pointer(Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(940_113)),
            ))
            .into(),
        ]
        .into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    assert!(imported.observe_symbolic(&wrong).is_none());
    let mut wrong_fact = definition.clone();
    wrong_fact.facts.clear();
    let arbitrary = entry
        .import_checked_control_wrapper(&state, &selected, &wrong_fact, &PureFactContext::new())
        .unwrap();
    let arbitrary_count = arbitrary
        .observe_symbolic(&description)
        .unwrap()
        .written_entry_count()
        .clone();
    assert!(arbitrary_count.operand_view().variable().is_some());
    assert_ne!(arbitrary_count, count_word(0));
    assert_eq!(
        &arbitrary_count,
        entry
            .import_checked_control_wrapper(&state, &selected, &wrong_fact, &PureFactContext::new())
            .unwrap()
            .observe_symbolic(&description)
            .unwrap()
            .written_entry_count()
    );
    assert!(!arbitrary.checked_empty_population(&description));
    assert!(
        entry
            .import_checked_control_wrapper(&state, &selected, &definition, &PureFactContext::new())
            .is_ok()
    );
    let missing = ExecutionState::new().with_population_creation_tracking();
    assert!(
        entry
            .import_checked_control_wrapper(
                &missing,
                &selected,
                &definition,
                &PureFactContext::new()
            )
            .is_err()
    );
}

#[test]
fn helper_call_transfers_authority_and_member_without_changing_total() {
    let block = AddressBase::Heap(940_106);
    let description = member_description(block.clone());
    let caller = CreationEvents::new().created(block.clone());
    let (caller, _) = caller.checked_establish(&block, &description).unwrap();
    let (caller, _) = caller
        .checked_member_exchange(&block, &description, true)
        .unwrap();
    let callee = caller.enter_call();
    assert!(!callee.owns_population_authority(&description));
    let entry = callee
        .transfer_call_fact(&caller, &callee, &description, true)
        .unwrap()
        .transfer_call_fact(&caller, &callee, &description, false)
        .unwrap();
    assert_eq!(entry.observe(&block, "reference"), Ok(1));
    assert!(entry.owns_population_authority(&description));
    assert!(
        !entry
            .return_to(&caller)
            .owns_population_authority(&description)
    );
    assert_eq!(
        entry.finish_call(&caller),
        Err(CreationRefusal::OutstandingOwnership)
    );
    let returned = entry
        .transfer_call_fact(&callee, &caller, &description, false)
        .unwrap()
        .transfer_call_fact(&callee, &caller, &description, true)
        .unwrap();
    let resumed = returned.finish_call(&caller).unwrap();
    assert!(resumed.owns_population_authority(&description));
    assert!(!returned.owns_population_authority(&description));
    assert_eq!(resumed.observe(&block, "reference"), Ok(1));
    assert_eq!(returned.finish_call(&caller).unwrap(), resumed);
    assert_ne!(resumed.enter_call(), callee);
    assert_eq!(
        resumed.transfer_call_fact(&callee, &caller, &description, false),
        Err(CreationRefusal::MissingMembers)
    );
}

#[test]
fn checked_member_exchange_conserves_exact_authority_total() {
    let block = AddressBase::Heap(940_105);
    let description = member_description(block.clone());
    let created = CreationEvents::new().created(block.clone());
    assert_eq!(
        created.observe(&block, "reference"),
        Err(CreationRefusal::MissingAuthority)
    );
    assert_eq!(
        created
            .checked_member_exchange(&block, &description, true)
            .err(),
        Some(CreationRefusal::MissingAuthority)
    );
    let established = created.establish(&block, "reference").unwrap();
    assert_eq!(established.observe(&block, "reference"), Ok(0));
    assert_eq!(
        established
            .checked_member_exchange(&block, &description, false)
            .err(),
        Some(CreationRefusal::MissingMembers)
    );
    let (one, birth) = established
        .checked_member_exchange(&block, &description, true)
        .unwrap();
    assert!(birth.matches(&established, &one, &description, true));
    assert!(!birth.matches(&established, &one, &description, false));
    assert!(!birth.matches(&created, &one, &description, true));
    assert_eq!(one.observe(&block, "reference"), Ok(1));
    assert_eq!(
        one.retire_authority(&block, "reference"),
        Err(CreationRefusal::OutstandingMembers)
    );
    let (zero, death) = one
        .checked_member_exchange(&block, &description, false)
        .unwrap();
    assert!(death.matches(&one, &zero, &description, false));
    assert_eq!(zero.observe(&block, "reference"), Ok(0));
    assert_eq!(
        zero.checked_member_exchange(&block, &description, false)
            .err(),
        Some(CreationRefusal::MissingMembers)
    );
    assert_eq!(
        zero.retire_authority(&block, "reference")
            .unwrap()
            .observe(&block, "reference"),
        Err(CreationRefusal::MissingAuthority)
    );
}

#[test]
fn a_cached_symbolic_transfer_requires_the_quantity_equality_in_each_branch() {
    let owned = count_variable(998902);
    let requested = count_variable(998903);
    let block = AddressBase::Heap(998901);
    let description = member_description(block.clone());
    let bounds = PureFactContext::new()
        .assume_condition_field(
            StoredConditionTerm::signed_int32_at_least_views(
                owned.operand_view(),
                count_word(0).operand_view(),
            ),
            true,
        )
        .assume_condition_field(
            StoredConditionTerm::signed_int32_at_least_views(
                count_word(i32::MAX as u32).operand_view(),
                owned.operand_view(),
            ),
            true,
        );
    let equal = bounds.clone().assume_condition_field(
        count_compare(CompareRelation::Equal, &owned, &requested),
        true,
    );
    for allowed_first in [false, true] {
        let entry = CreationEvents::new()
            .created(block.clone())
            .establish(&block, "reference")
            .unwrap();
        let (born, _) = entry
            .checked_member_exchange_quantity(
                &block,
                &description,
                true,
                owned.operand_view(),
                &bounds,
            )
            .unwrap();
        let child = born.enter_call();
        for allowed in [allowed_first, !allowed_first, allowed_first] {
            let facts = if allowed { &equal } else { &bounds };
            let result = child.transfer_call_fact_quantity(
                &born,
                &child,
                &description,
                false,
                requested.operand_view(),
                facts,
            );
            if allowed {
                assert!(result.is_ok());
            } else {
                assert_eq!(result.unwrap_err(), CreationRefusal::MissingMembers);
            }
        }
    }
}

#[test]
fn equal_symbolic_population_quantities_retain_each_branch_read() {
    let _session = crate::kernel::VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(998905));
    let points = [
        point.clone().for_exact_read(),
        point.for_indexed_cell_read(),
    ];
    let words = points.each_ref().map(|point| {
        StoredMachineTerm::from_root(
            KernelMemoryRead::at(point.clone(), &address)
                .scalar_operand(MachineIntegerType::Int32, LoadKind::Int32),
        )
        .unwrap()
    });
    assert_eq!(
        words[0].operand_view().written_scalar_key(),
        words[1].operand_view().written_scalar_key(),
    );
    assert!(points[0].written_read_key() != points[1].written_read_key());
    let block = AddressBase::Heap(998906);
    let description = member_description(block.clone());
    for order in [[0, 1], [1, 0]] {
        let entry = CreationEvents::new()
            .created(block.clone())
            .establish(&block, "reference")
            .unwrap();
        let branches = order.map(|index| {
            let quantity = &words[index];
            let facts = PureFactContext::new()
                .assume_condition_field(
                    StoredConditionTerm::signed_int32_at_least_views(
                        quantity.operand_view(),
                        count_word(0).operand_view(),
                    ),
                    true,
                )
                .assume_condition_field(
                    StoredConditionTerm::signed_int32_at_least_views(
                        count_word(i32::MAX as u32).operand_view(),
                        quantity.operand_view(),
                    ),
                    true,
                );
            entry
                .checked_member_exchange_quantity(
                    &block,
                    &description,
                    true,
                    quantity.operand_view(),
                    &facts,
                )
                .unwrap()
                .0
        });
        assert!(entry.observed_symbolic_batch(&block, "reference").is_none());
        for (index, branch) in order.into_iter().zip(&branches) {
            let (base, quantity) = branch.observed_symbolic_batch(&block, "reference").unwrap();
            let (point, selected_address, kind) = quantity.operand_view().read_point().unwrap();
            assert_eq!(base, 0);
            assert_eq!(selected_address, &address);
            assert_eq!(LoadKind::Int32, kind);
            assert!(point.written_read_key() == points[index].written_read_key());
        }
    }
}

#[test]
fn opaque_import_retains_the_first_entry_count_read_in_each_branch() {
    let _session = crate::kernel::VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(998907));
    let points = [
        point.clone().for_exact_read(),
        point.for_indexed_cell_read(),
    ];
    let [early, late] = points.map(|point| {
        StoredMachineTerm::from_root(
            KernelMemoryRead::at(point, &address)
                .scalar_operand(MachineIntegerType::Int32, LoadKind::Int32),
        )
        .unwrap()
    });
    assert_eq!(early, late);
    let description = member_description(AddressBase::ExternalArgument);
    for order in [[&early, &late], [&late, &early]] {
        let entry = CreationEvents::new();
        let branches = order.map(|quantity| {
            entry
                .import_opaque_contract_population_inner(
                    &description,
                    0,
                    Some(quantity.clone()),
                    None,
                    None,
                )
                .unwrap()
        });
        assert!(entry.observe_symbolic(&description).is_none());
        for (index, branch) in branches.iter().enumerate() {
            let replay = branch
                .import_opaque_contract_population_inner(
                    &description,
                    0,
                    Some(order[1 - index].clone()),
                    None,
                    None,
                )
                .unwrap();
            let selected = replay
                .observe_symbolic(&description)
                .unwrap()
                .into_current_count();
            assert!(!selected.has_written_output());
            let root = selected.producer_root().expect("retained population read");
            let view = crate::kernel::MachineOperandView::Shared(&root);
            let (point, selected_address, kind) = view.read_point().unwrap();
            let written = order[index].operand_view();
            let (expected, _, _) = written.read_point().unwrap();
            assert_eq!(selected_address, &address);
            assert_eq!(LoadKind::Int32, kind);
            assert!(point.written_read_key() == expected.written_read_key());
            let written = replay
                .observe_symbolic(&description)
                .unwrap()
                .written_entry_count()
                .clone();
            assert_eq!(&selected, &written);
        }
    }
}

#[test]
fn checked_member_exchange_requires_exact_field_free_anchor_and_holder() {
    let block = AddressBase::Heap(940_106);
    let established = CreationEvents::new()
        .created(block.clone())
        .establish(&block, "reference")
        .unwrap();
    let base = member_description(block.clone());
    let offset = ResourceDescription::new(
        "reference".into(),
        vec![
            crate::kernel::test_terms::int32_pointer(Address::new(
                block.clone(),
                AddressOffset::constant(4),
            ))
            .into(),
        ]
        .into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    let wrong_block = AddressBase::Heap(940_107);
    let fielded = ResourceDescription::new(
        "reference".into(),
        base.arguments().to_vec().into(),
        ResourceFieldSchema::new(vec![("value".into(), ResourceFieldType::Integer)]).unwrap(),
    );
    for invalid in [&offset, &fielded] {
        assert_eq!(
            established
                .checked_member_exchange(&block, invalid, true)
                .err(),
            Some(CreationRefusal::InvalidMember)
        );
    }
    assert_eq!(
        established
            .checked_member_exchange(&wrong_block, &base, true)
            .err(),
        Some(CreationRefusal::InvalidMember)
    );
    let callee = established.enter_call();
    assert_eq!(
        callee.observe(&block, "reference"),
        Err(CreationRefusal::MissingAuthority)
    );
    assert_eq!(
        callee.checked_member_exchange(&block, &base, true).err(),
        Some(CreationRefusal::MissingAuthority)
    );
}

#[test]
fn opaque_nested_numeric_custody_transfer_and_return() {
    let description = member_description(AddressBase::ExternalArgument);
    let entry = CreationEvents::new()
        .import_opaque_contract_population(&description, 2)
        .unwrap();
    assert!(entry.tracks_population(&description));
    let child = entry.enter_call();
    assert!(matches!(
        child.checked_member_exchange(&AddressBase::ExternalArgument, &description, false),
        Err(CreationRefusal::MissingAuthority)
    ));
    let sent = child
        .transfer_call_fact(&entry, &child, &description, true)
        .unwrap();
    assert_eq!(
        sent,
        child
            .transfer_call_fact(&entry, &child, &description, true)
            .unwrap()
    );
    assert!(sent.owns_population_authority(&description));
    assert!(
        !sent
            .return_to(&entry)
            .owns_population_authority(&description)
    );
    assert!(matches!(
        sent.checked_member_exchange(&AddressBase::ExternalArgument, &description, false),
        Err(CreationRefusal::MissingMembers)
    ));
    let sent = sent
        .transfer_call_fact(&entry, &child, &description, false)
        .unwrap();
    assert_eq!(
        sent.0
            .opaque_imports
            .get(&description)
            .unwrap()
            .owned_members,
        2
    );
    assert_eq!(
        sent.finish_call(&entry),
        Err(CreationRefusal::OutstandingOwnership)
    );
    let (spent, _) = sent
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    assert_eq!(
        spent
            .0
            .opaque_imports
            .get(&description)
            .unwrap()
            .owned_members,
        1
    );
    assert!(!spent.owns_population_member(&description));
    let returned = spent
        .transfer_call_fact(&child, &entry, &description, true)
        .unwrap();
    let returned = returned.finish_call(&entry).unwrap();
    assert!(returned.owns_population_authority(&description));
    assert!(returned.owns_population_member(&description));
    assert!(returned.spent_imported_member_since(&entry, &description));
    assert_eq!(
        returned
            .0
            .opaque_imports
            .get(&description)
            .unwrap()
            .owned_members,
        1
    );
}

#[test]
fn opaque_returned_authority_cannot_strand_members() {
    let description = member_description(AddressBase::ExternalArgument);
    let entry = CreationEvents::new()
        .import_opaque_contract_population(&description, 1)
        .unwrap();
    let child = entry.enter_call();
    let sent = child
        .transfer_call_fact(&entry, &child, &description, true)
        .unwrap()
        .transfer_call_fact(&entry, &child, &description, false)
        .unwrap();
    let authority_returned = sent
        .transfer_call_fact(&child, &entry, &description, true)
        .unwrap();
    assert_eq!(
        authority_returned.finish_call(&entry),
        Err(CreationRefusal::OutstandingOwnership)
    );
    assert!(matches!(
        authority_returned.checked_member_exchange(
            &AddressBase::ExternalArgument,
            &description,
            false
        ),
        Err(CreationRefusal::MissingAuthority)
    ));
    let all_returned = authority_returned
        .transfer_call_fact(&child, &entry, &description, false)
        .unwrap()
        .finish_call(&entry)
        .unwrap();
    assert!(all_returned.owns_population_member(&description));
    assert_eq!(
        all_returned.imported_member_delta_since_entry(&description),
        None
    );
}

#[test]
fn opaque_symbolic_nested_transfer_refuses_splitting_and_preserves_global_total() {
    let description = member_description(AddressBase::ExternalArgument);
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            0,
            Some(count_word(7)),
            Some(count_word(3)),
            None,
        )
        .unwrap();
    let child = entry.enter_call();
    let authority_only = child
        .transfer_call_fact(&entry, &child, &description, true)
        .unwrap();
    assert_eq!(
        authority_only.transfer_call_fact_quantity(
            &entry,
            &child,
            &description,
            false,
            count_word(1).operand_view(),
            &PureFactContext::new()
        ),
        Err(CreationRefusal::InvalidQuantity)
    );
    let both = authority_only
        .transfer_call_fact_quantity(
            &entry,
            &child,
            &description,
            false,
            count_word(3).operand_view(),
            &PureFactContext::new(),
        )
        .unwrap();
    assert!(both.owns_population_member(&description));
    assert_eq!(
        both.observe_symbolic(&description)
            .unwrap()
            .written_entry_count(),
        &count_word(7)
    );
}

#[test]
fn proof_entry_keeps_opaque_assumptions_without_creator_privilege() {
    let description = member_description(AddressBase::ExternalArgument);
    let imported = CreationEvents::new()
        .import_opaque_contract_population(&description, 1)
        .unwrap();
    let block = AddressBase::Heap(777);
    let created = imported.created(block.clone());
    let proof = created.enter_proof_entry();
    assert!(proof.owns_population_authority(&description));
    assert!(!proof.created_here(&block));
    assert_eq!(
        proof.establish(&block, "reference"),
        Err(CreationRefusal::NotCreationEnvironment)
    );
}

#[test]
fn checked_empty_retirement_survives_free_but_not_a_new_lifetime() {
    let block = AddressBase::Heap(980_100);
    let description = member_description(block.clone());
    let created = CreationEvents::new().created(block.clone());
    assert!(!created.checked_empty_population(&description));
    let (established, _) = created.checked_establish(&block, &description).unwrap();
    assert!(!established.checked_empty_population(&description));
    let (retired, _) = established.checked_retire(&block, &description).unwrap();
    assert!(retired.checked_empty_population(&description));
    assert!(!retired.owns_population_authority(&description));
    assert!(
        retired
            .checked_member_exchange(&block, &description, true)
            .is_err()
    );
    let freed = retired.retired(&block).unwrap();
    assert!(freed.checked_empty_population(&description));
    let wrong_family = ResourceDescription::new(
        "other_reference".into(),
        description.arguments().to_vec().into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    assert!(!freed.checked_empty_population(&wrong_family));
    let wrong_offset = ResourceDescription::new(
        "reference".into(),
        vec![
            crate::kernel::test_terms::int32_pointer(Address::new(
                block.clone(),
                AddressOffset::constant(4),
            ))
            .into(),
        ]
        .into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    assert!(!freed.checked_empty_population(&wrong_offset));
    let recreated = freed.created(block.clone());
    assert!(!recreated.checked_empty_population(&description));
}

#[test]
fn opaque_retirement_requires_global_count_proof_not_local_exhaustion() {
    let description = member_description(AddressBase::ExternalArgument);
    let entry_count = count_variable(980_200);
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            1,
            Some(entry_count.clone()),
            None,
            None,
        )
        .unwrap();
    let (spent, _) = entry
        .checked_member_exchange(&AddressBase::ExternalArgument, &description, false)
        .unwrap();
    assert!(!spent.checked_empty_population(&description));
    assert_eq!(
        spent
            .checked_retire_imported(&description, &PureFactContext::new())
            .unwrap_err(),
        CreationRefusal::UnknownTotal
    );
    let wrong_total = PureFactContext::new().assume_proposition(Proposition::condition_is(
        count_compare(CompareRelation::Equal, &entry_count, &count_word(2)),
        true,
    ));
    assert!(
        spent
            .checked_retire_imported(&description, &wrong_total)
            .is_err()
    );
    let right_total = PureFactContext::new().assume_proposition(Proposition::condition_is(
        count_compare(CompareRelation::Equal, &entry_count, &count_word(1)),
        true,
    ));
    let (retired, _) = spent
        .checked_retire_imported(&description, &right_total)
        .unwrap();
    assert!(retired.checked_empty_population(&description));
    assert!(!retired.owns_population_authority(&description));
}

#[test]
fn imported_retirement_supports_empty_and_complete_numeric_populations() {
    let description = member_description(AddressBase::ExternalArgument);
    for quantity in [0, 1, 3, 2147483647] {
        let events = CreationEvents::new()
            .import_opaque_contract_population_inner(
                &description,
                quantity,
                Some(count_word(quantity)),
                None,
                None,
            )
            .unwrap();
        let spent = if quantity == 0 {
            events
        } else {
            events
                .checked_member_exchange_quantity(
                    &AddressBase::ExternalArgument,
                    &description,
                    false,
                    count_word(quantity).operand_view(),
                    &PureFactContext::new(),
                )
                .unwrap()
                .0
        };
        let (retired, _) = spent
            .checked_retire_imported(&description, &PureFactContext::new())
            .unwrap();
        assert!(retired.checked_empty_population(&description));
        assert!(!retired.owns_population_authority(&description));
    }
}

#[test]
fn imported_symbolic_retirement_requires_spent_custody_and_global_zero() {
    let description = member_description(AddressBase::ExternalArgument);
    let quantity = count_variable(980_210);
    let total = count_variable(980_211);
    let assumptions = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::GreaterEqual, &quantity, &count_word(0)),
        true,
    );
    let held = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            0,
            Some(total.clone()),
            Some(quantity.clone()),
            None,
        )
        .unwrap();
    let total_zero = assumptions.clone().assume_condition_field(
        count_compare(CompareRelation::Equal, &total, &count_word(0)),
        true,
    );
    assert_eq!(
        held.check_imported_retirement(&description, &total_zero),
        Err(CreationRefusal::OutstandingMembers)
    );
    let spent = held
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap()
        .0;
    assert_eq!(
        spent.check_imported_retirement(&description, &assumptions),
        Err(CreationRefusal::UnknownTotal)
    );
    let all_owned = assumptions.assume_condition_field(
        count_compare(CompareRelation::Equal, &total, &quantity),
        true,
    );
    let (retired, _) = spent
        .checked_retire_imported(&description, &all_owned)
        .unwrap();
    assert!(retired.checked_empty_population(&description));
    assert!(!retired.owns_population_authority(&description));
    assert!(retired.observe_symbolic(&description).is_none());
    assert_eq!(
        retired.imported_member_delta_since_entry(&description),
        spent.imported_member_delta_since_entry(&description),
    );
    assert!(
        retired
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &description,
                true,
                count_word(1).operand_view(),
                &all_owned,
            )
            .is_err()
    );
    assert_eq!(
        retired.check_imported_retirement(&description, &all_owned),
        Err(CreationRefusal::MissingAuthority)
    );
}

#[test]
fn opaque_numeric_count_keeps_multiple_births_and_deaths() {
    let block = AddressBase::ExternalArgument;
    let description = member_description(block.clone());
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 2, Some(count_word(7)), None, None)
        .unwrap();
    let mut born = entry.clone();
    for expected in 1..=2 {
        born = born
            .checked_member_exchange(&block, &description, true)
            .unwrap()
            .0;
        assert_eq!(born.observe_symbolic(&description).unwrap().delta, expected);
    }
    let mut restored = born;
    for expected in [1, 0] {
        restored = restored
            .checked_member_exchange(&block, &description, false)
            .unwrap()
            .0;
        assert_eq!(
            restored.observe_symbolic(&description).unwrap().delta,
            expected
        );
    }
    for expected in [-1, -2] {
        restored = restored
            .checked_member_exchange(&block, &description, false)
            .unwrap()
            .0;
        assert_eq!(
            restored.observe_symbolic(&description).unwrap().delta,
            expected
        );
    }
    assert!(matches!(
        restored.checked_member_exchange(&block, &description, false),
        Err(CreationRefusal::MissingMembers)
    ));
}

#[test]
fn opaque_numeric_count_delta_survives_exact_call_custody() {
    let block = AddressBase::ExternalArgument;
    let description = member_description(block.clone());
    let mut caller = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 1, Some(count_word(7)), None, None)
        .unwrap();
    for _ in 0..2 {
        caller = caller
            .checked_member_exchange(&block, &description, true)
            .unwrap()
            .0;
    }
    assert_eq!(caller.observe_symbolic(&description).unwrap().delta, 2);
    let child = caller.enter_call();
    let sent = child
        .transfer_call_fact(&caller, &child, &description, true)
        .unwrap()
        .transfer_call_fact(&caller, &child, &description, false)
        .unwrap();
    assert_eq!(sent.observe_symbolic(&description).unwrap().delta, 2);
    let returned = sent
        .transfer_call_fact(&child, &caller, &description, false)
        .unwrap()
        .transfer_call_fact(&child, &caller, &description, true)
        .unwrap()
        .finish_call(&caller)
        .unwrap();
    assert_eq!(returned.observe_symbolic(&description).unwrap().delta, 2);
}

#[test]
fn opaque_numeric_count_observation_uses_exact_magnitude_and_overflow_guard() {
    let block = AddressBase::ExternalArgument;
    let description = member_description(block.clone());
    let Some([crate::kernel::ResourceFieldValue::Program(pointer)]) =
        (description.arguments()).fixed_values::<1>()
    else {
        panic!("pointer anchor")
    };
    let count = SpecExpression::CountedResourceCount {
        name: "reference".into(),
        arguments: vec![Some(SpecExpression::value(pointer.clone()))],
    };
    let evaluate = |events: CreationEvents| {
        let mut state =
            ExecutionState::new()
                .with_population_creation_tracking()
                .with_resource_context(ResourceContext::new().unchecked_with_fact(
                    ResourceFact::own(Resource::PopulationAuthority(description.clone())),
                ));
        Arc::make_mut(&mut state.population_effects).creation = Some(events);
        crate::kernel::spec::evaluate_spec_expression_paths_with_bindings(
            &state,
            &count,
            &PureFactContext::new(),
            &BTreeMap::new(),
            &mut ExecutionBudget::default(),
        )
        .unwrap()
    };
    let import = |entry_count| {
        CreationEvents::new()
            .import_opaque_contract_population_inner(
                &description,
                2,
                Some(count_word(entry_count)),
                None,
                None,
            )
            .unwrap()
    };
    let mut born = import(7);
    let mut spent = import(7);
    for _ in 0..2 {
        born = born
            .checked_member_exchange(&block, &description, true)
            .unwrap()
            .0;
        spent = spent
            .checked_member_exchange(&block, &description, false)
            .unwrap()
            .0;
    }
    assert_eq!(
        evaluate(born)[0].value.clone().into_native(),
        crate::kernel::test_terms::int32_literal_value(9)
    );
    assert_eq!(
        evaluate(spent)[0].value.clone().into_native(),
        crate::kernel::test_terms::int32_literal_value(5)
    );
    let mut overflow = import((i32::MAX - 1) as u32);
    for _ in 0..2 {
        overflow = overflow
            .checked_member_exchange(&block, &description, true)
            .unwrap()
            .0;
    }
    assert!(
        evaluate(overflow)[0]
            .obligations
            .iter()
            .any(|obligation| obligation.context() == Some("count(reference) fits in int32"))
    );
}

#[test]
fn count_uses_its_written_anchor_not_a_proven_alias() {
    let description = member_description(AddressBase::ExternalArgument);
    let Some([crate::kernel::ResourceFieldValue::Program(ProgramValue::Pointer(anchor))]) =
        (description.arguments()).fixed_values::<1>()
    else {
        panic!("pointer anchor")
    };
    let alias = Address::new(
        AddressBase::ExternalArgument,
        crate::kernel::test_terms::int32_var_offset(Variable(9_850_100), 4),
    );
    let count_of = |pointer: Pointer| SpecExpression::CountedResourceCount {
        name: "reference".into(),
        arguments: vec![Some(SpecExpression::value(ProgramValue::Pointer(pointer)))],
    };
    let anchor_count = count_of(anchor.clone());
    let alias_count = count_of(Pointer::new(alias.clone(), anchor.program_type()));
    let events = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 2, Some(count_word(7)), None, None)
        .unwrap();
    let mut state = ExecutionState::new()
        .with_population_creation_tracking()
        .with_resource_context(
            ResourceContext::new().unchecked_with_fact(ResourceFact::own(
                Resource::PopulationAuthority(description.clone()),
            )),
        );
    Arc::make_mut(&mut state.population_effects).creation = Some(events);
    let equal = PureFactContext::new().assume_condition(
        StoredConditionTerm::written_pointer_equal(
            &Pointer::new(alias, ProgramType::Int32.ptr()),
            &anchor.clone(),
        ),
        true,
    );
    let evaluate =
        |state: &ExecutionState, count: &SpecExpression, assumptions: &PureFactContext| {
            crate::kernel::spec::evaluate_spec_expression_paths_with_bindings(
                state,
                count,
                assumptions,
                &BTreeMap::new(),
                &mut ExecutionBudget::default(),
            )
        };
    assert_eq!(
        evaluate(&state, &anchor_count, &PureFactContext::new()).unwrap()[0]
            .value
            .clone()
            .into_native(),
        crate::kernel::test_terms::int32_literal_value(7)
    );
    assert!(
        evaluate(&state, &alias_count, &equal).is_err(),
        "lowering does not respell a count's anchor through a proven alias"
    );
    assert!(
        evaluate(
            &state.clone().with_resource_context(ResourceContext::new()),
            &anchor_count,
            &PureFactContext::new()
        )
        .is_err(),
        "a count needs its owned authority"
    );
    let mut foreign = state;
    Arc::make_mut(&mut foreign.population_effects).creation = Some(CreationEvents::new());
    assert!(
        evaluate(&foreign, &anchor_count, &PureFactContext::new()).is_err(),
        "an ownership head without authenticated ledger authority cannot supply a count"
    );
}

#[test]
fn allocation_companion_transfers_cleanup_without_creation_privilege() {
    let block = AddressBase::Heap(990_811);
    let caller = CreationEvents::new().created(block.clone());
    let helper = caller.enter_call();
    let held = helper
        .transfer_call_anchor(&caller, &helper, &block)
        .unwrap();
    assert_eq!(
        held,
        helper
            .transfer_call_anchor(&caller, &helper, &block)
            .unwrap()
    );
    assert!(!held.created_here(&block));
    assert_eq!(
        held.establish(&block, "reference"),
        Err(CreationRefusal::NotCreationEnvironment)
    );
    assert!(
        !held
            .retired(&block)
            .unwrap()
            .finish_call(&caller)
            .unwrap()
            .tracks_storage_anchor(&block)
    );
}

#[test]
fn borrowed_allocation_companion_returns_its_cleanup_obligation() {
    let block = AddressBase::Heap(990_812);
    let caller = CreationEvents::new().created(block.clone());
    let helper = caller.enter_call();
    let held = helper
        .transfer_call_anchor(&caller, &helper, &block)
        .unwrap();
    assert_eq!(
        held.finish_call(&caller),
        Err(CreationRefusal::OutstandingOwnership)
    );
    let returned = held
        .transfer_call_anchor(&held, &caller, &block)
        .unwrap()
        .finish_call(&caller)
        .unwrap();
    assert!(returned.created_here(&block));
    assert!(returned.retired(&block).is_ok());
}

#[test]
fn allocation_companion_cannot_free_storage_with_live_population() {
    let block = AddressBase::Heap(990_813);
    let caller = CreationEvents::new()
        .created(block.clone())
        .establish(&block, "reference")
        .unwrap();
    let helper = caller.enter_call();
    let held = helper
        .transfer_call_anchor(&caller, &helper, &block)
        .unwrap();
    assert_eq!(
        held.retired(&block),
        Err(CreationRefusal::OutstandingAuthority)
    );
    let unrelated = CreationEvents::new();
    assert!(
        held.transfer_call_anchor(&unrelated, &caller, &block)
            .is_err()
    );
}

mod wildcard_scope_tests {
    use super::*;

    fn description(block: &AddressBase, keys: &[u32]) -> ResourceDescription {
        let mut arguments = vec![
            crate::kernel::test_terms::int32_pointer(Address::new(
                block.clone(),
                AddressOffset::constant(0),
            ))
            .into(),
        ];
        arguments.extend(keys.iter().map(|key| AlgebraicValue::Program(int32(*key))));
        ResourceDescription::new(
            "slot".into(),
            arguments.into(),
            ResourceFieldSchema::new(vec![]).unwrap(),
        )
    }
    fn scope(block: &AddressBase, arity: usize) -> ResourceDescription {
        description(block, &[])
            .with_population_arity(arity)
            .unwrap()
    }

    fn opaque_scope(index: u32) -> (ResourceDescription, ResourceDescription) {
        let anchor = crate::kernel::test_terms::int32_pointer(Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::constant(i64::from(index) * 4),
        ));
        let scope = ResourceDescription::new(
            "slot".into(),
            vec![anchor.clone().into()].into(),
            ResourceFieldSchema::new(vec![]).unwrap(),
        )
        .with_population_arity(2)
        .unwrap();
        let member = ResourceDescription::new(
            "slot".into(),
            vec![anchor.into(), int32(7).into()].into(),
            ResourceFieldSchema::new(vec![]).unwrap(),
        );
        (scope, member)
    }

    #[test]
    fn wildcard_helper_borrows_exact_member_without_asserting_total() {
        let (scope, member) = opaque_scope(1);
        let entry = CreationEvents::new();
        let imported = entry
            .import_opaque_wildcard_population(&scope, &member)
            .unwrap();
        let total = imported
            .observe_symbolic(&scope)
            .unwrap()
            .written_entry_count()
            .clone();
        assert!(total.operand_view().variable().is_some());
        assert!(imported.owns_imported_population_member(&member));
        assert!(!imported.owns_imported_population_member(&scope));
        assert_eq!(
            imported
                .import_opaque_wildcard_population(&scope, &member)
                .unwrap(),
            imported
        );
        let (wrong_pool, wrong_member) = opaque_scope(2);
        assert!(
            entry
                .import_opaque_wildcard_population(&scope, &wrong_member)
                .is_err()
        );
        assert!(!imported.owns_imported_population_member(&wrong_member));
        let mut different_arguments = member.arguments().to_vec();
        different_arguments[1] = int32(8).into();
        let different_member = ResourceDescription::new(
            "slot".into(),
            different_arguments.into(),
            member.schema().clone(),
        );
        assert!(
            imported
                .import_opaque_wildcard_population(&scope, &different_member)
                .is_err()
        );
        let helper = imported.enter_call();
        let held = imported
            .transfer_call_fact(&imported, &helper, &scope, true)
            .unwrap();
        assert!(held.observe_symbolic(&scope).is_none());
        assert!(
            held.transfer_call_fact(&imported, &helper, &different_member, false)
                .is_err()
        );
        let held = held
            .transfer_call_fact(&imported, &helper, &member, false)
            .unwrap()
            .return_to(&helper);
        assert!(held.observe_symbolic(&wrong_pool).is_none());
        assert_eq!(
            held.observe_symbolic(&scope).unwrap().written_entry_count(),
            &total
        );
        assert!(held.finish_call(&imported).is_err());
        assert!(
            held.checked_member_exchange(&AddressBase::ExternalArgument, &member, true)
                .is_err()
        );
        let returned = held
            .transfer_call_fact(&helper, &imported, &member, false)
            .unwrap();
        let returned = returned
            .transfer_call_fact(&helper, &imported, &scope, true)
            .unwrap()
            .finish_call(&imported)
            .unwrap();
        assert_eq!(
            returned
                .observe_symbolic(&scope)
                .unwrap()
                .written_entry_count(),
            &total
        );
        assert!(returned.owns_imported_population_member(&member));
        assert!(
            returned
                .checked_establish(&AddressBase::ExternalArgument, &scope)
                .is_err()
        );
    }

    #[test]
    fn wildcard_helper_death_checks_identity_custody_and_single_transition() {
        let (scope, member) = opaque_scope(0);
        let entry = CreationEvents::new()
            .import_opaque_wildcard_population(&scope, &member)
            .unwrap();
        let count = entry.observe_symbolic(&scope).unwrap();
        assert!(
            count
                .written_entry_count()
                .operand_view()
                .variable()
                .is_some()
        );
        assert_eq!(count.entry_owned_members, 1);
        let death = |events: &CreationEvents, candidate: &ResourceDescription| {
            events.checked_member_exchange(&AddressBase::ExternalArgument, candidate, false)
        };
        let mut arguments = member.arguments().to_vec();
        arguments[1] = int32(8).into();
        let different =
            ResourceDescription::new("slot".into(), arguments.into(), member.schema().clone());
        assert!(death(&entry, &different).is_err());
        assert!(death(&entry, &opaque_scope(1).1).is_err());
        let helper = entry.enter_call();
        let authority_away = entry
            .transfer_call_fact(&entry, &helper, &scope, true)
            .unwrap();
        assert!(death(&authority_away, &member).is_err());
        let member_away = entry
            .transfer_call_fact(&entry, &helper, &member, false)
            .unwrap();
        assert!(death(&member_away, &member).is_err());
        let (spent, certificate) = death(&entry, &member).unwrap();
        assert!(certificate.matches(&entry, &spent, &member, false));
        assert!(!certificate.matches(&entry, &spent, &different, false));
        assert!(!certificate.matches(&entry, &spent, &member, true));
        assert!(!spent.owns_imported_population_member(&member));
        let after = spent.observe_symbolic(&scope).unwrap();
        assert_eq!(after.written_entry_count(), count.written_entry_count());
        assert_eq!(after.delta, -1);
        assert_eq!(
            spent.imported_member_delta_since_entry(&member),
            Some((false, count_word(1)))
        );
        assert!(
            spent
                .imported_member_delta_since_entry(&different)
                .is_none()
        );
        assert!(death(&spent, &member).is_err());
        assert!(
            spent
                .checked_member_exchange(&AddressBase::ExternalArgument, &member, true)
                .is_err()
        );
        assert!(
            spent
                .checked_establish(&AddressBase::ExternalArgument, &scope)
                .is_err()
        );
    }

    #[test]
    fn exact_member_count_of_an_opaque_population_is_its_own_term() {
        let (scope, member) = opaque_scope(0);
        let entry = CreationEvents::new()
            .import_opaque_wildcard_authority(&scope)
            .unwrap();
        let total = entry
            .observe_symbolic(&scope)
            .unwrap()
            .written_entry_count()
            .clone();
        // The member's count is its own term, never the total's value: a
        // proof derives `0` from an empty total with the
        // `population_member_count_zero` law.
        let exact = entry
            .observe_exact_member(&member)
            .unwrap()
            .written_entry_count()
            .clone();
        assert!(exact.operand_view().variable().is_some());
        assert_ne!(exact, total);
        let child = entry.enter_call();
        let away = entry
            .transfer_call_fact(&entry, &child, &scope, true)
            .unwrap();
        assert!(away.observe_exact_member(&member).is_err());
    }

    #[test]
    fn selected_member_count_matches_its_key_as_written() {
        let (scope, member) = opaque_scope(0);
        let imported = CreationEvents::new()
            .import_opaque_wildcard_population(&scope, &member)
            .unwrap();
        let mut arguments = member.arguments().to_vec();
        arguments[1] = AlgebraicValue::Program(ProgramValue::int32_variable(Variable(9_870_001)));
        let aliased = ResourceDescription::new(
            member.family().into(),
            arguments.into(),
            member.schema().clone(),
        );
        assert!(imported.observe_exact_member(&member).is_ok());
        assert!(
            imported.observe_exact_member(&aliased).is_err(),
            "a key that is not written as the member's does not select its count"
        );
    }

    #[test]
    fn exclusive_wildcard_members_keep_exact_custody_through_a_call() {
        let (scope, first) = opaque_scope(0);
        let different = |index| {
            let mut arguments = first.arguments().to_vec();
            arguments[1] = int32(index).into();
            ResourceDescription::new(
                first.family().into(),
                arguments.into(),
                first.schema().clone(),
            )
        };
        let second = different(8);
        let wrong = different(9);
        let entry = CreationEvents::new()
            .import_opaque_wildcard_authority(&scope)
            .unwrap();
        let count = entry
            .observe_symbolic(&scope)
            .unwrap()
            .written_entry_count()
            .clone();
        let bounds = PureFactContext::new().assume_condition_field(
            count_compare(
                CompareRelation::GreaterEqual,
                &count_word(i32::MAX as u32 - 3),
                &count,
            ),
            true,
        );
        let birth = |events: &CreationEvents, member: &ResourceDescription| {
            events
                .checked_exclusive_member_exchange_quantity(
                    &AddressBase::ExternalArgument,
                    member,
                    true,
                    count_word(1).operand_view(),
                    &bounds,
                )
                .unwrap()
                .0
        };
        let one = birth(&entry, &first);
        let two = birth(&one, &second);
        assert_eq!(two.observe_symbolic(&scope).unwrap().delta, 2);
        assert!(two.owns_imported_population_member(&first));
        assert!(two.owns_imported_population_member(&second));
        assert!(!two.owns_imported_population_member(&wrong));
        assert!(
            two.checked_member_exchange(&AddressBase::ExternalArgument, &wrong, false)
                .is_err()
        );
        assert!(two.observe_exact_member(&wrong).is_err());
        assert_eq!(
            two.observe_exact_member(&first)
                .unwrap()
                .written_entry_count(),
            &count_word(1)
        );
        let child = two.enter_call();
        let sent_first = child
            .transfer_call_fact(&two, &child, &scope, true)
            .unwrap()
            .transfer_call_fact(&two, &child, &first, false)
            .unwrap();
        let sent_second = child
            .transfer_call_fact(&two, &child, &scope, true)
            .unwrap()
            .transfer_call_fact(&two, &child, &second, false)
            .unwrap();
        assert_ne!(
            sent_first, sent_second,
            "memoization must include exact member identity"
        );
        assert!(sent_first.owns_imported_population_member(&first));
        assert!(!sent_first.owns_imported_population_member(&second));
        assert!(
            sent_first
                .checked_member_exchange(&AddressBase::ExternalArgument, &second, false)
                .is_err()
        );
        let spent = sent_first
            .checked_member_exchange(&AddressBase::ExternalArgument, &first, false)
            .unwrap()
            .0;
        assert!(
            spent
                .checked_member_exchange(&AddressBase::ExternalArgument, &first, false)
                .is_err()
        );
        let returned = spent
            .transfer_call_fact(&child, &two, &scope, true)
            .unwrap()
            .finish_call(&two)
            .unwrap();
        assert!(!returned.owns_imported_population_member(&first));
        assert!(returned.owns_imported_population_member(&second));
        assert_eq!(returned.observe_symbolic(&scope).unwrap().delta, 1);
        assert_eq!(
            returned
                .observe_exact_member(&first)
                .unwrap()
                .written_entry_count(),
            &count_word(0)
        );
        let three = birth(&returned, &wrong);
        assert!(
            three.observe_exact_member(&first).is_err(),
            "a later unresolved birth cannot preserve an old exact absence"
        );
        assert_eq!(
            three
                .observe_exact_member(&second)
                .unwrap()
                .written_entry_count(),
            &count_word(1)
        );
    }

    #[test]
    fn wildcard_helper_birth_and_consumption_check_bound_identity_and_custody() {
        let (scope, member) = opaque_scope(0);
        let entry = CreationEvents::new()
            .import_opaque_wildcard_authority(&scope)
            .unwrap();
        let count = entry.observe_symbolic(&scope).unwrap();
        assert!(
            count
                .written_entry_count()
                .operand_view()
                .variable()
                .is_some()
        );
        assert_eq!(count.entry_owned_members, 0);
        assert!(!entry.owns_imported_population_member(&member));
        let bounded = PureFactContext::new().assume_condition_field(
            count_add_overflows(count.written_entry_count(), &count_word(1)),
            false,
        );
        let birth = |events: &CreationEvents,
                     candidate: &ResourceDescription,
                     assumptions: &PureFactContext| {
            events.checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                candidate,
                true,
                count_word(1).operand_view(),
                assumptions,
            )
        };
        assert!(birth(&entry, &member, &PureFactContext::new()).is_err());
        let counter = count_variable(960_720);
        let counter_bound = PureFactContext::new().assume_condition_field(
            count_compare(
                CompareRelation::LessThan,
                &counter,
                &count_word(i32::MAX as u32),
            ),
            true,
        );
        // A bound on an unrelated counter grants nothing. An established
        // equality transports its bound without scanning ambient premises.
        assert!(birth(&entry, &member, &counter_bound).is_err());
        let equal_counter = counter_bound.assume_condition_field(
            count_compare(
                CompareRelation::Equal,
                count.written_entry_count(),
                &counter,
            ),
            true,
        );
        assert!(birth(&entry, &member, &equal_counter).is_ok());
        let at_max = PureFactContext::new().assume_condition_field(
            count_compare(
                CompareRelation::Equal,
                count.written_entry_count(),
                &count_word(i32::MAX as u32),
            ),
            true,
        );
        assert!(birth(&entry, &member, &at_max).is_err());
        let (wrong_scope, wrong_member) = opaque_scope(1);
        assert!(birth(&entry, &wrong_member, &bounded).is_err());
        let other = entry
            .import_opaque_wildcard_authority(&wrong_scope)
            .unwrap();
        assert!(birth(&other, &wrong_member, &bounded).is_err());
        let (issued, certificate) = birth(&entry, &member, &bounded).unwrap();
        assert!(certificate.matches(&entry, &issued, &member, true));
        assert!(!certificate.matches(&entry, &issued, &wrong_member, true));
        assert_eq!(issued.observe_symbolic(&scope).unwrap().delta, 1);
        assert!(issued.owns_imported_population_member(&member));
        assert_eq!(
            issued.imported_member_delta_since_entry(&member),
            Some((true, count_word(1)))
        );
        assert!(
            issued
                .imported_member_delta_since_entry(&wrong_member)
                .is_none()
        );
        let mut arguments = member.arguments().to_vec();
        arguments[1] = int32(8).into();
        let different =
            ResourceDescription::new("slot".into(), arguments.into(), member.schema().clone());
        assert!(
            issued
                .imported_member_delta_since_entry(&different)
                .is_none()
        );
        assert!(birth(&issued, &different, &bounded).is_err());
        assert!(
            issued
                .checked_member_exchange(&AddressBase::ExternalArgument, &different, false)
                .is_err()
        );
        let (returned, death) = issued
            .checked_member_exchange(&AddressBase::ExternalArgument, &member, false)
            .unwrap();
        assert!(death.matches(&issued, &returned, &member, false));
        assert!(!death.matches(&issued, &returned, &different, false));
        let restored = returned.observe_symbolic(&scope).unwrap();
        assert_eq!(restored.written_entry_count(), count.written_entry_count());
        assert_eq!(restored.delta, 0);
        assert!(!returned.owns_imported_population_member(&member));
        assert!(
            returned
                .checked_member_exchange(&AddressBase::ExternalArgument, &member, false)
                .is_err()
        );

        assert!(
            issued
                .checked_establish(&AddressBase::ExternalArgument, &scope)
                .is_err()
        );
    }

    #[test]
    fn local_numeric_batch_preserves_exact_wildcard_counts() {
        let pool = AddressBase::Heap(991_202);
        let scope = scope(&pool, 2);
        let selected = description(&pool, &[1]);
        let other = description(&pool, &[2]);
        let empty = CreationEvents::new()
            .created(pool.clone())
            .checked_establish(&pool, &scope)
            .unwrap()
            .0;
        let facts = PureFactContext::new();
        let issued = empty
            .checked_member_exchange_quantity(
                &pool,
                &selected,
                true,
                count_word(3).operand_view(),
                &facts,
            )
            .unwrap()
            .0;
        let spent = issued
            .checked_member_exchange_quantity(
                &pool,
                &selected,
                false,
                count_word(2).operand_view(),
                &facts,
            )
            .unwrap()
            .0;
        assert_eq!(spent.observe(&pool, scope.family()), Ok(1));
        assert_eq!(
            spent
                .observe_exact_member(&selected)
                .unwrap()
                .written_entry_count(),
            &count_word(1)
        );
        assert_eq!(
            spent
                .observe_exact_member(&other)
                .unwrap()
                .written_entry_count(),
            &count_word(0)
        );
        assert!(
            spent
                .checked_member_exchange_quantity(
                    &pool,
                    &other,
                    false,
                    count_word(1).operand_view(),
                    &facts,
                )
                .is_err()
        );
    }

    #[test]
    fn exact_counts_preserve_multiplicity_and_require_current_authority() {
        let pool = AddressBase::Heap(950_001);
        let scope = scope(&pool, 3);
        let (empty, _) = CreationEvents::new()
            .created(pool.clone())
            .checked_establish(&pool, &scope)
            .unwrap();
        let first = description(&pool, &[1, 10]);
        let second = description(&pool, &[2, 20]);
        let count = |events: &CreationEvents, member: &ResourceDescription| {
            events
                .observe_exact_member(member)
                .unwrap()
                .written_entry_count()
                .clone()
        };
        assert_eq!(count(&empty, &first), count_word(0));
        let (one, _) = empty.checked_member_exchange(&pool, &first, true).unwrap();
        let (two, _) = one.checked_member_exchange(&pool, &first, true).unwrap();
        let (three, _) = two.checked_member_exchange(&pool, &second, true).unwrap();
        assert_eq!(count(&three, &first), count_word(2));
        assert_eq!(count(&three, &second), count_word(1));
        let (spent, _) = three.checked_member_exchange(&pool, &first, false).unwrap();
        assert_eq!(count(&spent, &first), count_word(1));
        assert_eq!(count(&spent, &second), count_word(1));
        let helper = spent.enter_call();
        let transferred = spent
            .transfer_call_fact(&spent, &helper, &scope, true)
            .unwrap();
        assert!(transferred.observe_exact_member(&first).is_err());
        let held = transferred.return_to(&helper);
        assert_eq!(count(&held, &first), count_word(1));
    }

    #[test]
    fn exact_helper_count_is_arbitrary_and_survives_checked_consumption() {
        let (scope, member) = opaque_scope(0);
        let entry = CreationEvents::new()
            .import_opaque_wildcard_population(&scope, &member)
            .unwrap();
        let exact = entry.observe_exact_member(&member).unwrap();
        let total = entry.observe_symbolic(&scope).unwrap();
        assert!(
            exact
                .written_entry_count()
                .operand_view()
                .variable()
                .is_some()
        );
        assert_ne!(exact.written_entry_count(), total.written_entry_count());
        assert_eq!(exact.entry_owned_members, 1);
        assert_eq!(exact.delta, 0);
        let (spent, _) = entry
            .checked_member_exchange(&AddressBase::ExternalArgument, &member, false)
            .unwrap();
        let after = spent.observe_exact_member(&member).unwrap();
        assert_eq!(after.written_entry_count(), exact.written_entry_count());
        assert_eq!(after.delta, -1);
        assert_eq!(entry.observe_exact_member(&member).unwrap().delta, 0);
        let (_, foreign) = opaque_scope(1);
        assert!(spent.observe_exact_member(&foreign).is_err());
    }

    #[test]
    fn exact_counts_do_not_treat_unresolved_indices_as_absent() {
        let pool = AddressBase::Heap(950_002);
        let scope = scope(&pool, 2);
        let (empty, _) = CreationEvents::new()
            .created(pool.clone())
            .checked_establish(&pool, &scope)
            .unwrap();
        let known = description(&pool, &[7]);
        let mut arguments = known.arguments().to_vec();
        arguments[1] = AlgebraicValue::Program(ProgramValue::int32_variable(
            Variable::allocate_fresh().unwrap(),
        ));
        let unknown =
            ResourceDescription::new("slot".into(), arguments.into(), known.schema().clone());
        let (one, _) = empty
            .checked_member_exchange(&pool, &unknown, true)
            .unwrap();
        assert!(one.observe_exact_member(&known).is_err());
        let (zero, _) = one.checked_member_exchange(&pool, &unknown, false).unwrap();
        assert_eq!(
            zero.observe_exact_member(&known)
                .unwrap()
                .written_entry_count(),
            &count_word(0)
        );
    }

    #[test]
    fn exact_count_identity_ignores_pointer_casts_and_qualifiers() {
        let pool = AddressBase::Heap(950_004);
        let scope = scope(&pool, 2);
        let (empty, _) = CreationEvents::new()
            .created(pool.clone())
            .checked_establish(&pool, &scope)
            .unwrap();
        let mut arguments = description(&pool, &[0]).arguments().to_vec();
        let pointer = crate::kernel::test_terms::int32_pointer(Address::new(
            AddressBase::Heap(950_005),
            AddressOffset::constant(4),
        ));
        arguments[1] = pointer.clone().into();
        let member = ResourceDescription::new(
            "slot".into(),
            arguments.clone().into(),
            scope.schema().clone(),
        );
        let (one, _) = empty.checked_member_exchange(&pool, &member, true).unwrap();
        let ProgramValue::Pointer(pointer) = pointer else {
            unreachable!()
        };
        arguments[1] = ProgramValue::Pointer(pointer.with_type(ProgramType::Void.ptr())).into();
        let cast =
            ResourceDescription::new("slot".into(), arguments.into(), scope.schema().clone());
        assert_eq!(
            one.observe_exact_member(&cast)
                .unwrap()
                .written_entry_count(),
            &count_word(1)
        );
        let (zero, _) = one.checked_member_exchange(&pool, &cast, false).unwrap();
        assert_eq!(
            zero.observe_exact_member(&member)
                .unwrap()
                .written_entry_count(),
            &count_word(0)
        );
    }

    #[test]
    fn exact_count_never_reports_zero_for_an_unindexed_batch() {
        let pool = AddressBase::Heap(950_006);
        let scope = scope(&pool, 2);
        let (empty, _) = CreationEvents::new()
            .created(pool.clone())
            .checked_establish(&pool, &scope)
            .unwrap();
        let member = description(&pool, &[7]);
        let quantity = StoredMachineTerm::variable(
            MachineIntegerType::Int32,
            Variable::allocate_fresh().unwrap(),
        );
        let facts = PureFactContext::new()
            .assume_condition_field(
                count_compare(CompareRelation::GreaterEqual, &quantity, &count_word(0)),
                true,
            )
            .assume_condition_field(
                count_compare(
                    CompareRelation::LessEqual,
                    &quantity,
                    &count_word(i32::MAX as u32),
                ),
                true,
            );
        let (batch, _) = empty
            .checked_member_exchange_quantity(&pool, &member, true, quantity.operand_view(), &facts)
            .unwrap();
        assert_eq!(
            batch.observe_exact_member(&member).err(),
            Some(CreationRefusal::UnknownTotal)
        );
    }

    #[test]
    fn wildcard_scope_checks_signature_and_conserves_aggregate_total() {
        let pool = AddressBase::Heap(920_001);
        let authority = scope(&pool, 3);
        let entry = CreationEvents::new().created(pool.clone());
        let (empty, _) = entry.checked_establish(&pool, &authority).unwrap();
        let first = description(&pool, &[1, 10]);
        let second = description(&pool, &[2, 20]);
        let (one, witness) = empty.checked_member_exchange(&pool, &first, true).unwrap();
        assert!(witness.matches(&empty, &one, &first, true));
        assert!(!witness.matches(&empty, &one, &second, true));
        let (two, _) = one.checked_member_exchange(&pool, &second, true).unwrap();
        assert_eq!(two.observe_term(&pool, "slot").unwrap(), count_word(2));
        assert_eq!(two.governing_authority(&first), Some(authority.clone()));
        assert!(two.checked_establish(&pool, &authority).is_err());
        assert!(two.checked_retire(&pool, &authority).is_err());
        assert!(
            two.checked_member_exchange(&pool, &description(&pool, &[1]), true)
                .is_err()
        );
        assert!(
            two.checked_member_exchange(&pool, &authority, true)
                .is_err()
        );
        let foreign = AddressBase::Heap(920_002);
        assert!(
            two.checked_member_exchange(&foreign, &description(&foreign, &[1, 10]), true)
                .is_err()
        );
        let (one, _) = two.checked_member_exchange(&pool, &second, false).unwrap();
        let (zero, _) = one.checked_member_exchange(&pool, &first, false).unwrap();
        let (retired, _) = zero.checked_retire(&pool, &authority).unwrap();
        assert!(retired.checked_empty_population(&authority));
        assert!(!retired.checked_empty_population(&description(&pool, &[])));
        assert!(!retired.checked_empty_population(&scope(&pool, 2)));
        assert!(retired.checked_establish(&pool, &authority).is_err());
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/population_authority/storage_creation/tests/wildcard_scope_tests.rs"
        );
    }
}

#[test]
fn retired_symbolic_batch_receipt_survives_helper_return_without_live_rights() {
    let description = member_description(AddressBase::ExternalArgument);
    let quantity = count_variable(980_220);
    let assumptions = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::GreaterEqual, &quantity, &count_word(0)),
        true,
    );
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            0,
            Some(quantity.clone()),
            Some(quantity.clone()),
            None,
        )
        .unwrap();
    let child = entry.enter_call();
    let authority = child
        .transfer_call_fact(&entry, &child, &description, true)
        .unwrap();
    let held = authority
        .transfer_call_fact_quantity(
            &entry,
            &child,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap();
    let spent = held
        .checked_member_exchange_quantity(
            &AddressBase::ExternalArgument,
            &description,
            false,
            quantity.operand_view(),
            &assumptions,
        )
        .unwrap()
        .0;
    assert_eq!(
        spent.finish_call(&entry).unwrap_err(),
        CreationRefusal::OutstandingOwnership
    );
    let retired = spent
        .checked_retire_imported(&description, &assumptions)
        .unwrap()
        .0;
    let returned = retired.finish_call(&entry).unwrap();
    assert!(returned.retired_imported_authority_since(&entry, &description));
    assert_eq!(
        returned.imported_member_delta_since_entry(&description),
        Some((false, quantity))
    );
    assert!(returned.checked_empty_population(&description));
    assert!(!returned.owns_population_authority(&description));
    assert!(!returned.owns_population_member(&description));
    assert!(returned.observe_symbolic(&description).is_none());
    assert!(
        returned
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &description,
                true,
                count_word(1).operand_view(),
                &assumptions
            )
            .is_err()
    );
    assert_eq!(
        returned
            .checked_retire_imported(&description, &assumptions)
            .unwrap_err(),
        CreationRefusal::MissingAuthority
    );
}

#[test]
fn helper_cleanup_must_retire_each_control_population_at_global_zero() {
    let slots = member_description(AddressBase::ExternalArgument);
    let private = ResourceDescription::new(
        "private".into(),
        slots.arguments().to_vec().into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    )
    .with_population_arity(2)
    .unwrap();
    let assumptions = PureFactContext::new();
    for private_total in [0, 1] {
        let entry = CreationEvents::new()
            .import_opaque_contract_population_inner(&slots, 3, Some(count_word(3)), None, None)
            .unwrap()
            .import_opaque_contract_population_with_member(
                &private,
                0,
                Some(count_word(private_total)),
                None,
                None,
                OpaqueMemberInputs::Quantity(None),
            )
            .unwrap();
        let child = entry.enter_call();
        let held = child
            .transfer_call_fact(&entry, &child, &slots, true)
            .unwrap()
            .transfer_call_fact(&entry, &child, &private, true)
            .unwrap()
            .transfer_call_fact_quantity(
                &entry,
                &child,
                &slots,
                false,
                count_word(3).operand_view(),
                &assumptions,
            )
            .unwrap();
        let spent = held
            .checked_member_exchange_quantity(
                &AddressBase::ExternalArgument,
                &slots,
                false,
                count_word(3).operand_view(),
                &assumptions,
            )
            .unwrap()
            .0;
        let retired_slots = spent
            .checked_retire_imported(&slots, &assumptions)
            .unwrap()
            .0;
        assert_eq!(
            retired_slots.finish_call(&entry).unwrap_err(),
            CreationRefusal::OutstandingOwnership
        );
        let result = retired_slots.checked_retire_imported(&private, &assumptions);
        if private_total == 0 {
            let returned = result.unwrap().0.finish_call(&entry).unwrap();
            assert!(returned.checked_empty_population(&slots));
            assert!(returned.checked_empty_population(&private));
            assert!(!returned.owns_population_authority(&slots));
            assert!(!returned.owns_population_authority(&private));
        } else {
            assert_eq!(result.unwrap_err(), CreationRefusal::UnknownTotal);
        }
    }
}

#[test]
fn local_named_wildcard_members_count_occurrences_not_field_values() {
    let block = AddressBase::Heap(940_502);
    let anchor = crate::kernel::test_terms::int32_pointer(Address::new(
        block.clone(),
        AddressOffset::constant(0),
    ));
    let schema = ResourceFieldSchema::new(vec![(
        "serial".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let scope = ResourceDescription::new(
        "ticket".into(),
        vec![anchor.clone().into()].into(),
        schema.clone(),
    )
    .with_population_arity(2)
    .unwrap();
    let created = CreationEvents::new().created(block.clone());
    let (empty, _) = created.checked_establish(&block, &scope).unwrap();
    let member = |tag, serial| {
        ResourceInstance::new(
            InstanceId::from_variable(Variable::allocate_fresh().unwrap()),
            "ticket".into(),
            vec![anchor.clone().into(), int32(tag).into()].into(),
            schema.clone(),
            vec![int32(serial).into()].into(),
        )
        .unwrap()
    };
    let first = member(7, 1);
    let second = member(7, 2);
    let absent = member(8, 99);
    let one = empty
        .checked_instance_exchange(&ResourceReference::from_instance(&first), true)
        .unwrap();
    let two = one
        .checked_instance_exchange(&ResourceReference::from_instance(&second), true)
        .unwrap();
    let exact = |events: &CreationEvents, instance: &ResourceInstance| {
        events
            .observe_exact_member(&ResourceDescription::from_instance(instance))
            .unwrap()
            .written_entry_count()
            .as_const()
            .unwrap()
    };
    assert_eq!(two.observe(&block, "ticket"), Ok(2));
    assert_eq!(exact(&two, &first), 2);
    assert_eq!(exact(&two, &absent), 0);
    assert_eq!(
        two.checked_retire(&block, &scope).err(),
        Some(CreationRefusal::OutstandingMembers)
    );
    let one = two
        .checked_instance_exchange(&ResourceReference::from_instance(&first), false)
        .unwrap();
    assert_eq!(exact(&one, &second), 1);
    let zero = one
        .checked_instance_exchange(&ResourceReference::from_instance(&second), false)
        .unwrap();
    assert_eq!(exact(&zero, &first), 0);
    zero.checked_retire(&block, &scope).unwrap();
}

#[test]
fn local_numeric_batch_splits_and_requires_owned_authority() {
    let block = AddressBase::Heap(991_200);
    let description = member_description(block.clone());
    let created = CreationEvents::new().created(block.clone());
    let exchange = |state: &CreationEvents, produce: bool, amount: u32| {
        state.checked_member_exchange_quantity(
            &block,
            &description,
            produce,
            count_word(amount).operand_view(),
            &PureFactContext::new(),
        )
    };
    assert!(exchange(&created, true, 0).is_err());
    let empty = created.checked_establish(&block, &description).unwrap().0;
    let three = exchange(&empty, true, 3).unwrap().0;
    assert_eq!(three.observe(&block, description.family()), Ok(3));
    assert!(three.checked_retire(&block, &description).is_err());
    let (two, certificate) = exchange(&three, false, 1).unwrap();
    assert!(certificate.matches(&three, &two, &description, false));
    assert!(!certificate.matches(&empty, &two, &description, false));
    assert_eq!(two.observe(&block, description.family()), Ok(2));
    assert!(exchange(&two, false, 3).is_err());
    let zero = exchange(&two, false, 2).unwrap().0;
    assert_eq!(zero.observe(&block, description.family()), Ok(0));
    assert!(exchange(&zero, false, 1).is_err());
    for produce in [false, true] {
        let unchanged = exchange(&zero, produce, 0).unwrap().0;
        assert_eq!(unchanged.observe(&block, description.family()), Ok(0));
    }
    let retired = zero.checked_retire(&block, &description).unwrap().0;
    assert!(exchange(&retired, true, 0).is_err());
    let maximum = exchange(&empty, true, i32::MAX as u32).unwrap().0;
    assert!(exchange(&maximum, true, 1).is_err());
    assert!(exchange(&empty, true, u32::MAX).is_err());
}

#[test]
fn local_numeric_batch_work_does_not_grow_with_quantity() {
    let block = AddressBase::Heap(991_201);
    let description = member_description(block.clone());
    let empty = CreationEvents::new()
        .created(block.clone())
        .checked_establish(&block, &description)
        .unwrap()
        .0;
    let work = [2, 64, 65536, i32::MAX as u32].map(|amount| {
        let (issued, measured) = crate::persistent::measure_persistent_work(|| {
            empty
                .checked_member_exchange_quantity(
                    &block,
                    &description,
                    true,
                    count_word(amount).operand_view(),
                    &PureFactContext::new(),
                )
                .unwrap()
                .0
        });
        assert_eq!(issued.observe(&block, description.family()), Ok(amount));
        let (spent, consume_work) = crate::persistent::measure_persistent_work(|| {
            issued
                .checked_member_exchange_quantity(
                    &block,
                    &description,
                    false,
                    count_word(amount).operand_view(),
                    &PureFactContext::new(),
                )
                .unwrap()
                .0
        });
        assert_eq!(spent.observe(&block, description.family()), Ok(0));
        (measured, consume_work)
    });
    assert!(work[0].0 > 0 && work[0].1 > 0, "{work:?}");
    assert!(work.iter().all(|n| *n == work[0]), "{work:?}");
}

#[test]
fn authority_contract_entry_retains_only_authenticated_member_bounds() {
    let block = AddressBase::ExternalArgument;
    let description = ResourceDescription::new(
        "reference".into(),
        vec![
            ProgramValue::typed_pointer(
                Address::new(block, AddressOffset::constant(0)),
                ProgramType::Int32.ptr(),
            )
            .into(),
        ]
        .into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    let authority = ResourceFact::own(Resource::PopulationAuthority(description.clone()));
    let member = ResourceFact::own(Resource::Composite {
        name: description.family().into(),
        arguments: description.arguments().to_vec().into(),
    });
    let member_spec = ResourceSpec::composite(
        ResourceAccessMode::Own,
        "reference".into(),
        vec![crate::kernel::program_expression::variable("p")],
        vec![ProgramType::Int32.ptr()],
    );
    let authority_spec = ResourceSpec::new(
        ResourceTerm::PopulationAuthority {
            population_arity: None,
            protected: Box::new(ResourceTypeSpec {
                resource: Box::new(member_spec.clone()),
                schema: description.schema().clone(),
            }),
            state_source: ResourceStateSource::Current,
        },
        ResourceAccessMode::Own,
        ResourceQuantity::One,
        ResourceTransferRole::Borrow,
        ResourceStateSource::Current,
    )
    .unwrap();
    let function = program_function(
        ProgramType::Void,
        "inspect",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        program_return(program_void_value()),
    )
    .with_resource_summary(vec![authority_spec, member_spec.clone()], vec![])
    .with_composite_resource_definitions(vec![CompositeResourceDefinition::new(
        "reference",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![],
        vec![],
    )]);
    let AlgebraicValue::Program(pointer) = &description
        .arguments()
        .get(0)
        .expect("argument index")
        .into_native()
    else {
        unreachable!();
    };
    let member_only_function = function
        .clone()
        .with_resource_summary(vec![member_spec], vec![]);
    let arguments = [ProgramExpression::value(pointer.clone())];
    for tracked_quantity in [0, 1] {
        let root = crate::kernel::SurfaceEntryRoot::empty();
        let state = ExecutionState::new()
            .with_population_creation_tracking()
            .with_resource_context(
                ResourceContext::new_with_equalities(root.context())
                    .unchecked_with_facts([authority.clone(), member.clone()]),
            )
            .import_opaque_population(&authority, tracked_quantity)
            .unwrap();
        let count = state
            .population_effects
            .creation
            .as_ref()
            .unwrap()
            .observe_symbolic(&description)
            .unwrap()
            .written_entry_count()
            .clone();
        let root = root.register_surface_entry(state.resources());
        let (entry, _) = crate::kernel::program_function_contract_entry_with_refusal(
            &state,
            &function,
            &arguments,
            Some(&root),
        )
        .unwrap();
        let lower_bound = Proposition::condition_is(
            // `states` is an exact lookup. Match the count evaluator's
            // canonical orientation, rather than asking it to prove `1 <= n`.
            count_compare(CompareRelation::GreaterEqual, &count, &count_word(1)),
            true,
        );
        assert_eq!(entry.states(&lower_bound), tracked_quantity == 1);
        assert!(
            !entry.states(&Proposition::condition_is(
                count_compare(CompareRelation::Equal, &count, &count_word(1)),
                true
            )),
            "one locally owned member does not imply an exact global count"
        );
        let member_root = crate::kernel::SurfaceEntryRoot::empty();
        let without_authority = state.with_resource_context(
            ResourceContext::new_with_equalities(member_root.context())
                .unchecked_with_fact(member.clone()),
        );
        let member_root = member_root.register_surface_entry(without_authority.resources());
        let (entry_without_authority, _) =
            crate::kernel::program_function_contract_entry_with_refusal(
                &without_authority,
                &member_only_function,
                &arguments,
                Some(&member_root),
            )
            .unwrap();
        assert!(
            !entry_without_authority.states(&lower_bound),
            "ledger membership without owned authority does not authorize a count fact"
        );
    }
}

#[test]
fn named_authority_import_is_read_only_and_lookup_scales() {
    check_named_authority_import(None);
}

#[test]
fn wildcard_named_authority_import_is_read_only_and_lookup_scales() {
    for arity in [2, 3] {
        check_named_authority_import(Some(arity));
    }
}

fn check_named_authority_import(arity: Option<usize>) {
    let base = member_description(AddressBase::ExternalArgument);
    let schema = ResourceFieldSchema::new(vec![(
        "serial".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let mut description = ResourceDescription::new(
        "ticket".into(),
        base.arguments().to_vec().into(),
        schema.clone(),
    );
    if let Some(arity) = arity {
        description = description.with_population_arity(arity).unwrap();
    }
    let mut pattern = ResourceDescription::new(
        "ticket".into(),
        description.arguments().to_vec().into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
    );
    if let Some(arity) = arity {
        pattern = pattern.with_population_arity(arity).unwrap();
    }
    let mut instance_arguments = description.arguments().to_vec();
    if let Some(arity) = arity {
        for key in 0..arity - 1 {
            instance_arguments.push(int32(7 + key as u32).into());
        }
    }
    let instance = ResourceInstance::new(
        InstanceId::from_variable(Variable::allocate_fresh().unwrap()),
        "ticket".into(),
        instance_arguments.into(),
        schema,
        vec![int32(7).into()].into(),
    )
    .unwrap();
    let reference = ResourceReference::from_instance(&instance);
    let authority = ResourceFact::own(Resource::PopulationAuthority(description.clone()));
    let resources = ResourceContext::new().unchecked_with_facts([
        authority.clone(),
        ResourceFact::own(Resource::Instance(instance.clone())),
    ]);
    let state = ExecutionState::new()
        .with_population_creation_tracking()
        .with_resource_context(resources);
    let imported = if arity.is_some() {
        state.import_opaque_wildcard_authority(&authority).unwrap()
    } else {
        state.import_opaque_population_inputs(&authority).unwrap()
    };
    assert_eq!(imported.resources(), state.resources());
    assert_eq!(
        imported.owned_resource_instance(instance.identity()),
        Some(&instance)
    );
    assert!(
        state
            .clone()
            .with_resource_context(ResourceContext::new())
            .import_opaque_population_inputs(&authority)
            .is_err()
    );
    let doubled = ResourceFact::own_quantity(
        Resource::PopulationAuthority(description.clone()),
        count_word(2),
    );
    assert!(
        state
            .clone()
            .with_resource_context(ResourceContext::new().unchecked_with_fact(doubled.clone()))
            .import_opaque_population_inputs(&doubled)
            .is_err()
    );
    let mut work = Vec::new();
    for size in [16, 64, 256] {
        let mut source = CreationEvents::new();
        for index in 0..size {
            let unrelated = ResourceDescription::new(
                format!("unrelated_{index}"),
                description.arguments().to_vec().into(),
                description.schema().clone(),
            );
            source = source
                .import_observable_named_authority(&unrelated)
                .unwrap();
        }
        // Same family, different explicit anchor: field recovery must not
        // select the first imported population merely by family or block.
        let other_pattern = pattern.map_values(|_| {
            AlgebraicValue::Program(ProgramValue::typed_pointer(
                Address::new(AddressBase::ExternalArgument, AddressOffset::constant(4)),
                ProgramType::Int32.ptr(),
            ))
        });
        let mut other_description = ResourceDescription::new(
            "ticket".into(),
            other_pattern.arguments().to_vec().into(),
            description.schema().clone(),
        );
        if let Some(arity) = arity {
            other_description = other_description.with_population_arity(arity).unwrap();
        }
        source = source
            .import_observable_named_authority(&other_description)
            .unwrap();
        assert_eq!(
            source.population_type_description(&other_pattern),
            other_description
        );
        let (entry, measured) = crate::persistent::measure_persistent_work(|| {
            let entry = source
                .import_observable_named_authority(&description)
                .unwrap();
            assert_eq!(entry.population_type_description(&pattern), description);
            entry
        });
        work.push(measured);
        let exact = ResourceDescription::new(
            description.family().into(),
            instance.arguments().to_vec().into(),
            description.schema().clone(),
        );
        let exact_count = arity.map(|_| {
            let observed = entry.observe_exact_member(&exact).unwrap();
            assert!(
                observed
                    .written_entry_count()
                    .operand_view()
                    .variable()
                    .is_some()
            );
            assert_eq!(observed.delta, 0);
            assert_eq!(observed.entry_owned_members, 0);
            assert_eq!(
                entry
                    .observe_exact_member(&exact)
                    .unwrap()
                    .written_entry_count(),
                observed.written_entry_count()
            );
            observed.written_entry_count().clone()
        });
        let count = entry.observe_symbolic(&description).unwrap();
        assert!(
            count
                .written_entry_count()
                .operand_view()
                .variable()
                .is_some()
        );
        assert_eq!(count.entry_owned_members, 0);
        assert_eq!(count.delta, 0);
        assert!(!entry.owns_population_member(&description));
        assert_eq!(
            entry
                .import_observable_named_authority(&description)
                .unwrap(),
            entry
        );
        assert_eq!(
            entry.checked_instance_exchange(&reference, false).err(),
            Some(CreationRefusal::InvalidMember)
        );
        assert_eq!(
            entry.checked_instance_exchange(&reference, true).err(),
            Some(CreationRefusal::InvalidMember)
        );
        for produce in [false, true] {
            assert_eq!(
                entry
                    .checked_member_exchange_quantity(
                        &AddressBase::ExternalArgument,
                        &description,
                        produce,
                        count_word(1).operand_view(),
                        &PureFactContext::new(),
                    )
                    .err(),
                Some(CreationRefusal::InvalidMember)
            );
        }
        let mut wrong_schema = ResourceDescription::new(
            "ticket".into(),
            description.arguments().to_vec().into(),
            ResourceFieldSchema::new(vec![(
                "serial".into(),
                ResourceFieldType::Program(ProgramType::UInt8),
            )])
            .unwrap(),
        );
        if let Some(arity) = arity {
            wrong_schema = wrong_schema.with_population_arity(arity).unwrap();
        }
        assert_eq!(
            entry.import_observable_named_authority(&wrong_schema).err(),
            Some(CreationRefusal::OpaqueImportConflict)
        );
        assert_eq!(entry.population_type_description(&pattern), description);
        let helper = entry.enter_call();
        let moved = entry
            .transfer_call_fact(&entry, &helper, &description, true)
            .unwrap();
        assert!(moved.observe_symbolic(&description).is_none());
        assert_eq!(moved.population_type_description(&pattern), description);
        let held = moved.return_to(&helper);
        assert_eq!(
            held.observe_symbolic(&description)
                .unwrap()
                .written_entry_count(),
            count.written_entry_count()
        );
        assert!(
            held.transfer_call_fact(&entry, &helper, &description, true)
                .is_err()
        );
        assert!(
            held.transfer_call_fact(&entry, &helper, &description, false)
                .is_err()
        );
        let returned = held
            .transfer_call_fact(&helper, &entry, &description, true)
            .unwrap()
            .finish_call(&entry)
            .unwrap();
        if let Some(exact_count) = exact_count {
            assert_eq!(
                returned
                    .observe_exact_member(&exact)
                    .unwrap()
                    .written_entry_count(),
                &exact_count
            );
        }
        assert_eq!(
            returned
                .observe_symbolic(&description)
                .unwrap()
                .written_entry_count(),
            count.written_entry_count()
        );
    }
    assert!(work[0] > 0 && work[2] <= work[0] + 256, "{work:?}");
    assert!(
        CreationEvents::new()
            .import_observable_contract_population(&description, 0)
            .is_err()
    );
    assert!(
        CreationEvents::new()
            .created(AddressBase::Heap(941_020))
            .import_observable_named_authority(&description)
            .is_err()
    );
}

#[test]
fn exact_symbolic_birth_does_not_infer_custody_from_bounds() {
    let block = AddressBase::ExternalArgument;
    let description = member_description(block.clone());
    let quantity = count_variable(990_002);
    let entry = CreationEvents::new()
        .import_opaque_contract_population_inner(&description, 0, Some(count_word(0)), None, None)
        .unwrap();
    let bounds = PureFactContext::new()
        .assume_condition_field(
            count_compare(CompareRelation::GreaterEqual, &quantity, &count_word(0)),
            true,
        )
        .assume_condition_field(
            count_compare(CompareRelation::GreaterEqual, &count_word(10), &quantity),
            true,
        );
    let first = entry
        .checked_member_exchange_quantity(
            &block,
            &description,
            true,
            quantity.operand_view(),
            &bounds,
        )
        .unwrap()
        .0;
    assert!(
        first
            .0
            .opaque_imports
            .get(&description)
            .unwrap()
            .symbolic_delta
            .is_some()
    );
    assert_eq!(
        first
            .checked_member_exchange_quantity(
                &block,
                &description,
                true,
                quantity.operand_view(),
                &bounds,
            )
            .unwrap_err(),
        CreationRefusal::InvalidQuantity
    );
    let negative = PureFactContext::new().assume_condition_field(
        count_compare(CompareRelation::Equal, &quantity, &count_word(u32::MAX)),
        true,
    );
    assert!(
        entry
            .checked_member_exchange_quantity(
                &block,
                &description,
                true,
                quantity.operand_view(),
                &negative,
            )
            .is_err()
    );
}

#[test]
fn numeric_member_birth_overflow_is_not_missing_custody() {
    let block = AddressBase::ExternalArgument;
    let description = member_description(block.clone());
    let full = CreationEvents::new()
        .import_opaque_contract_population_inner(
            &description,
            i32::MAX as u32,
            Some(count_word(i32::MAX as u32)),
            None,
            None,
        )
        .unwrap();
    assert_eq!(
        full.checked_member_exchange_quantity(
            &block,
            &description,
            true,
            count_word(1).operand_view(),
            &PureFactContext::new(),
        )
        .unwrap_err(),
        CreationRefusal::PopulationCountOverflow
    );
    assert!(full.owns_population_member(&description));
    assert_eq!(
        full.observe_symbolic(&description)
            .unwrap()
            .written_entry_count(),
        &count_word(i32::MAX as u32)
    );
}

#[test]
fn imported_named_exact_counts_refuse_unresolved_neighbor_effects() {
    let anchor = crate::kernel::test_terms::int32_pointer(Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::constant(0),
    ));
    let schema = ResourceFieldSchema::new(vec![(
        "serial".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let scope = ResourceDescription::new(
        "ticket".into(),
        vec![anchor.clone().into()].into(),
        schema.clone(),
    )
    .with_population_arity(2)
    .unwrap();
    let member = |identity, tag| {
        ResourceInstance::new(
            InstanceId::from_variable(Variable(identity)),
            "ticket".into(),
            vec![
                anchor.clone().into(),
                crate::kernel::test_terms::int32_variable_value(tag).into(),
            ]
            .into(),
            schema.clone(),
            vec![int32(7).into()].into(),
        )
        .unwrap()
    };
    let first = member(998_001, 998_101);
    let second = member(998_002, 998_102);
    let entry = CreationEvents::new()
        .import_observable_named_authority(&scope)
        .unwrap();
    let one = entry.checked_imported_instance_consumption(&first).unwrap();
    assert_eq!(
        one.observe_exact_member(&ResourceDescription::from_instance(&first))
            .unwrap()
            .delta,
        -1
    );
    assert!(
        one.observe_exact_member(&ResourceDescription::from_instance(&second))
            .is_err()
    );
    let two = one.checked_imported_instance_consumption(&second).unwrap();
    assert_eq!(
        two.observe_symbolic(&scope).unwrap().combined_delta(),
        Some((false, count_word(2)))
    );
    assert!(
        two.observe_exact_member(&ResourceDescription::from_instance(&first))
            .is_err(),
        "the unresolved indices may alias"
    );
}

#[test]
fn diverged_paths_that_create_the_same_storage_record_the_same_state() {
    // Reduced from the moved-child `match ... ensuring` of the since-retired
    // `examples/rbtree/rbtree-erase/rbtree_erase_spine.click`: each arm declares the
    // same call-result local after the arms' ledgers have diverged, so each
    // mints its own anchor for it. The branch join must see one state.
    let start = CreationEvents::new();
    let scratch = AddressBase::Heap(940_120);
    let shared = AddressBase::Heap(940_121);
    let retired_scratch = start
        .created(scratch.clone())
        .retired(&scratch)
        .expect("an unused lifetime ends");
    assert_ne!(retired_scratch, start);
    let left = retired_scratch.created(shared.clone());
    let right = start.created(shared.clone());
    assert_ne!(left, right);
    assert!(!left.records_same_state_as(&right));
    assert!(left.records_same_state_up_to_fresh_anchors(&right));
    assert!(right.records_same_state_up_to_fresh_anchors(&left));

    // An anchor with an established population is named by its registration
    // and population, so the two are no longer the same state.
    let left_established = left
        .establish(&shared, "reference")
        .expect("the creating path establishes an empty population");
    let right_established = right
        .establish(&shared, "reference")
        .expect("the creating path establishes an empty population");
    assert!(!left_established.records_same_state_up_to_fresh_anchors(&right_established));

    // Different storage is a different state, whatever its anchors.
    let other = start.created(AddressBase::Heap(940_122));
    assert!(!left.records_same_state_up_to_fresh_anchors(&other));
    assert!(
        !left.records_same_state_up_to_fresh_anchors(&right.created(AddressBase::Heap(940_123)))
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/population_authority/storage_creation/tests.rs");
}
