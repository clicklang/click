use super::*;
use crate::kernel::VerificationSession;

fn fixture(fields: u32) -> (ExecutionState, ProgramExpression, AggregateLayout) {
    let source = SymbolicMemory::local_pointer("source");
    let layout = AggregateLayout::new(
        fields * 8,
        8,
        (0..fields)
            .map(|i| AggregateField::new(format!("field{i}"), i * 8, ProgramType::Int32))
            .collect(),
    );
    let mut memory =
        SymbolicMemory::new().with_uninitialized_block(source.base.clone(), layout.size_bytes());
    for i in 0..fields {
        memory = memory.store(source.offset_by_bytes(i * 8), int32(i));
    }
    let state = ExecutionState::new().with_memory(memory);
    (
        state,
        ProgramExpression::value(ProgramValue::typed_pointer(
            source,
            ProgramType::UInt8.ptr(),
        )),
        layout,
    )
}

fn materialize(
    state: &ExecutionState,
    source: &ProgramExpression,
    layout: &AggregateLayout,
    budget: &mut ExecutionBudget,
) -> ExecutionState {
    let mut paths = execute_program_aggregate_step_paths(
        state,
        &[0],
        source,
        &AggregateResultLayout {
            layout: layout.clone(),
            declared_class: None,
        },
        &PureFactContext::default(),
        budget,
    )
    .unwrap();
    assert_eq!(paths.len(), 1);
    match paths.pop().unwrap().outcome {
        StatementOutcome::Normal(state) => *state,
        outcome => panic!("aggregate result: {outcome:?}"),
    }
}

#[test]
fn aggregate_results_have_anonymous_storage_and_end_with_their_expression() {
    let _session = VerificationSession::enter();
    let (state, source, layout) = fixture(2);
    let mut budget = ExecutionBudget::for_new_execution();
    let result = materialize(&state, &source, &layout, &mut budget);
    let pointer = result.aggregate_step_objects.get(&0).unwrap().clone();
    assert!(matches!(pointer.base, AddressBase::Temporary(_)));
    assert_eq!(
        result.memory().known_value(&pointer.offset_by_bytes(8)),
        Some(int32(1))
    );
    assert_eq!(result.locals, state.locals);
    let store = crate::kernel::program_typed_store(
        ProgramExpression::value(ProgramValue::typed_pointer(
            pointer.clone(),
            ProgramType::Int32.ptr(),
        )),
        ProgramExpression::value(int32(12)),
        ProgramType::Int32,
    );
    assert!(matches!(
        execute_execution_statement(&result, &store, &PureFactContext::default()),
        Some(StatementOutcome::UndefinedBehavior(_))
    ));

    let ended = end_aggregate_step_lifetimes(&result, &[0]).unwrap();
    assert!(!ended.memory().has_block(&pointer.base));
    assert!(ended.step_result(0).is_none());
    assert!(ended.aggregate_step_objects.is_empty());
    let read =
        crate::kernel::program_return(ProgramExpression::Load(Box::new(ProgramExpression::value(
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32.ptr()),
        ))));
    assert!(matches!(
        execute_execution_statement(&ended, &read, &PureFactContext::default()),
        Some(StatementOutcome::UndefinedBehavior(_))
    ));
    // A historical result keeps its own state; re-execution allocates a new object.
    assert!(result.memory().has_block(&pointer.base));
    let again = materialize(&ended, &source, &layout, &mut budget);
    assert_ne!(&pointer, again.aggregate_step_objects.get(&0).unwrap());
}

#[test]
fn aggregate_result_copies_pointer_fields_without_copying_or_retiring_the_pointee() {
    let _session = VerificationSession::enter();
    let backing = SymbolicMemory::local_pointer("backing");
    let source = SymbolicMemory::local_pointer("source");
    let value = ProgramValue::typed_pointer(backing.clone(), ProgramType::Int32.ptr());
    let layout = AggregateLayout::new(
        8,
        8,
        vec![AggregateField::new("data", 0, ProgramType::Int32.ptr())],
    );
    let state = ExecutionState::new().with_memory(
        SymbolicMemory::new()
            .with_block(backing.base.clone(), 4)
            .store(backing.clone(), int32(9))
            .with_block(source.base.clone(), 8)
            .store(source.clone(), value.clone()),
    );
    let copied = materialize(
        &state,
        &ProgramExpression::value(ProgramValue::typed_pointer(
            source,
            ProgramType::UInt8.ptr(),
        )),
        &layout,
        &mut ExecutionBudget::for_new_execution(),
    );
    let destination = copied.aggregate_step_objects.get(&0).unwrap();
    assert_eq!(copied.memory().known_value(destination), Some(value));
    let ended = end_aggregate_step_lifetimes(&copied, &[0]).unwrap();
    assert_eq!(ended.memory().known_value(&backing), Some(int32(9)));
    assert!(ended.memory().has_block(&backing.base));
}

#[test]
fn aggregate_result_rejects_an_uninitialized_source_field() {
    let _session = VerificationSession::enter();
    let (mut state, source, layout) = fixture(2);
    state.set_memory(
        SymbolicMemory::new()
            .with_uninitialized_block("local:source", 16)
            .store(SymbolicMemory::local_pointer("source"), int32(0)),
    );
    let paths = execute_program_aggregate_step_paths(
        &state,
        &[0],
        &source,
        &AggregateResultLayout {
            layout: layout.clone(),
            declared_class: None,
        },
        &PureFactContext::default(),
        &mut ExecutionBudget::for_new_execution(),
    )
    .unwrap();
    assert!(matches!(
        paths[0].outcome,
        StatementOutcome::UndefinedBehavior(UndefinedBehavior::UninitializedRead)
    ));
}

#[test]
fn aggregate_array_field_decay_keeps_the_element_pointer_type() {
    let _session = VerificationSession::enter();
    let source = SymbolicMemory::local_pointer("array");
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_uninitialized_block(source.base.clone(), 16));
    let pointer = ProgramValue::typed_pointer(source, ProgramType::UInt8.ptr());
    for (array_type, pointer_type) in [
        (ProgramType::Int32.array(2), ProgramType::Int32.ptr()),
        (ProgramType::Float64.array(2), ProgramType::Float64.ptr()),
    ] {
        let expression = crate::kernel::program_expression::typed_load(
            ProgramExpression::value(pointer.clone()),
            array_type,
        );
        let paths = evaluate_program_expression_paths(
            &state,
            &expression,
            &PureFactContext::default(),
            &mut ExecutionBudget::for_new_execution(),
        )
        .unwrap();
        assert_eq!(paths.len(), 1);
        assert_eq!(
            paths[0].outcome,
            ExpressionOutcome::Value(pointer.clone().retag_pointer(pointer_type))
        );
    }
}

mod scaling_tests {
    use super::*;
    include!("../../../scaling_tests/kernel/eval/statements/aggregate_results.rs");
}

#[test]
fn loop_test_retires_aggregate_storage_on_true_and_false_outcomes() {
    let _session = VerificationSession::enter();
    let (state, source, layout) = fixture(2);
    let result = materialize(
        &state,
        &source,
        &layout,
        &mut ExecutionBudget::for_new_execution(),
    );
    let pointer = result.aggregate_step_objects.get(&0).unwrap().clone();
    for truth in [false, true] {
        let statement = ProgramStatement::LoopTest {
            condition: crate::kernel::program_expression::int32_literal(u32::from(truth)),
            aggregate_steps: vec![0],
        };
        let outcome = execute_execution_statement(&result, &statement, &PureFactContext::default())
            .expect("the condition and its cleanup have one successor");
        let ended = match (truth, outcome) {
            (true, StatementOutcome::Normal(state))
            | (false, StatementOutcome::LoopTestFalse(state)) => state,
            (_, outcome) => panic!("unexpected test outcome {outcome:?}"),
        };
        assert!(!ended.memory().has_block(&pointer.base));
        assert!(ended.aggregate_step_objects.is_empty());
        assert!(ended.step_result(0).is_none());
    }
    assert!(
        result.memory().has_block(&pointer.base),
        "each decision forks the original state"
    );
}

#[test]
fn statement_truth_tests_keep_symbolic_match_guards_retained() {
    use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport, KernelTermImport};

    let _session = VerificationSession::enter();
    let ty = KernelType::Program(ProgramType::Int32);
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let matched = KernelMatch::fixture(
        ty.clone(),
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
            },
            KernelTerm::variable(ty, Variable(996_037)),
        )],
    )
    .unwrap()
    .into_term();
    let condition = ProgramExpression::value(ExecutionValue::Shared(matched.clone()));
    let branch = |value| ProgramStatement::Return(ProgramExpression::value(int32(value)));
    let statements = [
        crate::kernel::program_if(condition.clone(), branch(1), branch(0)),
        ProgramStatement::LoopTest {
            condition: condition.clone(),
            aggregate_steps: vec![],
        },
    ];
    let before = (
        KernelTermExport::machine_export_count(),
        KernelMatch::scalar_output_count(),
    );
    let state = ExecutionState::new();
    let facts = PureFactContext::new();
    for statement in statements {
        let paths = execute_execution_statement_paths(
            &state,
            &statement,
            &facts,
            ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
            &mut ExecutionBudget::for_new_execution(),
        )
        .unwrap();
        assert_eq!(paths.len(), 2);
        assert!(
            crate::kernel::eval::locate_undefined_behavior(
                &state,
                &statement,
                &facts,
                &UndefinedBehavior::DivisionByZero,
            )
            .is_none()
        );
        for truth in [false, true] {
            assert!(paths.iter().any(|path| match &path.outcome {
                StatementOutcome::Normal(_) => truth,
                StatementOutcome::LoopTestFalse(_) => !truth,
                StatementOutcome::Return { value, .. } =>
                    value.matches_native(&int32(u32::from(truth))),
                _ => false,
            }));
        }
    }
    let paths = execute_program_assert_paths(
        &state,
        &condition,
        Some("matched value"),
        &facts,
        &mut ExecutionBudget::for_new_execution(),
    )
    .unwrap();
    assert_eq!(paths.len(), 2);
    let obligations: Vec<_> = paths.iter().flat_map(|path| &path.obligations).collect();
    let [obligation] = obligations.as_slice() else {
        panic!("exactly one assertion failure");
    };
    assert!(obligation.assertion_failure);
    assert_eq!(obligation.context.as_deref(), Some("matched value"));
    assert!(matches!(
        &obligation.proposition,
        Proposition::Equal(Term::ProgramValue(value), _)
            if value.value().shared() == Some(&matched)
    ));
    assert!(
        crate::kernel::eval::locate_undefined_behavior(
            &state,
            &ProgramStatement::Return(condition),
            &facts,
            &UndefinedBehavior::DivisionByZero,
        )
        .is_none()
    );
    assert_eq!(
        (
            KernelTermExport::machine_export_count(),
            KernelMatch::scalar_output_count(),
        ),
        before
    );
}

/// `struct Cell<T> { value: T, reads: int }`, whose size and second offset
/// are terms over `T`, with both fields of a local `source` written.
fn generic_fixture() -> (ExecutionState, ProgramExpression, AggregateLayout) {
    let parameter = TypeParameterName::intern("T");
    let fields = [
        ("value", ProgramType::Parameter(parameter)),
        ("reads", ProgramType::Int32),
    ];
    let name = crate::kernel::SymbolicLayoutName::intern(
        "CopiedCell<T>",
        fields
            .iter()
            .map(|(name, ty)| (name.to_string(), *ty))
            .collect(),
    );
    let layout = AggregateLayout::new(
        crate::kernel::LayoutSize::Of(name),
        8,
        fields
            .iter()
            .enumerate()
            .map(|(index, (field, ty))| {
                AggregateField::new(
                    *field,
                    crate::kernel::LayoutOffset::Field(name, index as u32),
                    *ty,
                )
            })
            .collect(),
    );
    let source = SymbolicMemory::local_pointer("source");
    let mut memory = SymbolicMemory::new().with_block(source.base.clone(), layout.size());
    for (index, field) in layout.fields().iter().enumerate() {
        memory = memory.store(
            source.offset_by_layout(field.offset()),
            crate::kernel::functions::symbolic_call_result(
                field.program_type(),
                Variable(9_841_000 + index as u64),
            ),
        );
    }
    (
        ExecutionState::new().with_memory(memory),
        ProgramExpression::value(ProgramValue::typed_pointer(
            source,
            ProgramType::UInt8.ptr(),
        )),
        layout,
    )
}

/// A copy of a struct whose size is a term carries every field, and forgets
/// a cell the destination may overlap at an address it cannot place.
#[test]
fn a_generic_struct_copy_carries_its_fields_and_forgets_overlapped_cells() {
    let _session = VerificationSession::enter();
    let (state, source, layout) = generic_fixture();
    let target = Address::symbolic(Variable(9_841_100));
    let elsewhere = Address::symbolic(Variable(9_841_101));
    let memory = state
        .memory()
        .clone()
        .store(elsewhere.clone(), int32(7))
        .with_block(target.base.clone(), layout.size());
    let state = state.with_memory(memory.clone());
    let copied = crate::kernel::functions::copy_aggregate_fields_checked_at(
        &state,
        &state.program_point(),
        &SymbolicMemory::local_pointer("source"),
        &target,
        &layout,
        &PureFactContext::new(),
    )
    .unwrap();
    for field in layout.fields() {
        assert!(
            copied
                .known_value(&target.offset_by_layout(field.offset()))
                .is_some(),
            "{} was copied",
            field.name()
        );
    }
    assert!(memory.known_value(&elsewhere).is_some());
    assert!(copied.known_value(&elsewhere).is_none());

    // The whole statement takes the same step, for a local destination.
    let name = BindingName::from("destination");
    let mut state = declare_aggregate_local(
        &state,
        &name,
        &layout,
        None,
        &crate::kernel::PureFactContext::default(),
    )
    .unwrap();
    state.complete_staged_memory();
    let target = state.locals.slot(&name).expect("declared local").clone();
    let paths = execute_program_aggregate_copy_paths(
        &state,
        &state,
        &ProgramExpression::value(ProgramValue::typed_pointer(
            target,
            ProgramType::UInt8.ptr(),
        )),
        &source,
        &layout,
        AggregateCopyDestination::ResultTemporary,
        &PureFactContext::new(),
        &mut ExecutionBudget::for_new_execution(),
    )
    .unwrap();
    assert_eq!(paths.len(), 1);
    assert!(
        matches!(paths[0].outcome, StatementOutcome::Normal(_)),
        "{:?}",
        paths[0].outcome
    );
}

/// The false claim: a scalar local still holding its old value after an
/// object of unknown size was written at its address.
#[test]
fn a_generic_struct_copy_over_a_scalar_local_leaves_no_old_value() {
    let _session = VerificationSession::enter();
    let (_, _, layout) = generic_fixture();
    let slot = SymbolicMemory::local_pointer("x");
    let mut state = ExecutionState::new().with_memory(
        SymbolicMemory::new()
            .with_declared_scalar_block(slot.base.clone(), 4, ProgramType::Int32)
            .store(slot.clone(), int32(7)),
    );
    state.locals.set_uninitialized_with_all_qualifiers(
        "x",
        ProgramType::Int32,
        slot.clone(),
        false,
        false,
        false,
        false,
    );
    refresh_scalar_local_from_memory(&mut state, &slot, &PureFactContext::new());
    let old = state.locals.binding("x").cloned();
    assert!(matches!(old, Some(LocalBinding::Object { .. })), "{old:?}");
    let memory = state.memory().clone().store_invalidating_with_context(
        slot.clone(),
        int32(9),
        &PureFactContext::new(),
    );
    state.set_memory(memory);
    refresh_scalar_local_after_memory_store(
        &mut state,
        &slot,
        layout.size().extent(),
        &PureFactContext::new(),
    );
    assert_ne!(state.locals.binding("x").cloned(), old);
}
