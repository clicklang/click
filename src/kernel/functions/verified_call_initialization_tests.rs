use super::*;

fn local_pointer() -> Address {
    Address::new(
        AddressBase::Concrete("local:caller:x".to_string()),
        AddressOffset::constant(0),
    )
}

fn owned_cell_spec() -> ResourceSpec {
    ResourceSpec::owned_memory(MemorySegment::new(
        crate::kernel::program_expression::variable("p"),
        crate::kernel::program_expression::int32_literal(0),
        crate::kernel::program_expression::int32_literal(1),
    ))
}

fn uninitialized_cell_spec() -> ResourceSpec {
    ResourceSpec::owned_memory(
        MemorySegment::new(
            crate::kernel::program_expression::variable("p"),
            crate::kernel::program_expression::int32_literal(0),
            crate::kernel::program_expression::int32_literal(1),
        )
        .with_uninitialized(true),
    )
}

fn caller_state(pointer: &Address) -> ExecutionState {
    let resources =
        ResourceContext::new().unchecked_with_fact(ResourceFact::own(Resource::Memory(
            crate::kernel::test_terms::int32_literal_range(pointer.clone(), 0, 1),
        )));
    ExecutionState::new()
        .with_population_creation_tracking()
        .with_memory(SymbolicMemory::new().with_block(pointer.base.clone(), 4))
        .with_resource_context(resources)
}

fn apply(
    function: ProgramFunction,
    state: &ExecutionState,
    pointer: &Address,
) -> Vec<FunctionPath> {
    let environment =
        ExecutionEnvironment::new().with_verified_function_rule(VerifiedFunctionRule {
            pointer_result: None,
            function: function.clone(),
            descent_completion: None,
            concrete_loop_exits: None,
            loop_semantics: LoopSemantics::Verify,
            checked_callees: None,
            applied_tactics: Default::default(),
        });
    execute_program_function_call_paths(
        state,
        &function,
        &[crate::kernel::program_expression::pointer_value(
            pointer.clone(),
        )],
        &PureFactContext::new(),
        ExecutionContext::apply_verified_rules(&environment),
        &mut ExecutionBudget::new(),
    )
    .expect("verified call should execute")
}

#[test]
fn an_owning_call_requires_the_caller_to_initialize_the_range() {
    let pointer = local_pointer();
    let function = program_function(
        ProgramType::Int32,
        "read_owned",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        program_return(crate::kernel::program_expression::index(
            crate::kernel::program_expression::variable("p"),
            crate::kernel::program_expression::int32_literal(0),
        )),
    )
    .with_resource_summary(vec![owned_cell_spec()], Vec::new());
    let paths = apply(function, &caller_state(&pointer), &pointer);
    assert!(matches!(
        paths.as_slice(),
        [FunctionPath {
            outcome: FunctionOutcome::RuntimeError(RuntimeError::FunctionContract(message)),
            ..
        }] if message.contains("holds its range as initialized")
    ));
}

#[test]
fn owned_write_keeps_an_uninitialized_output_writable() {
    let pointer = local_pointer();
    let function = program_function(
        ProgramType::Void,
        "write_owned",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        program_store(
            crate::kernel::program_expression::index(
                crate::kernel::program_expression::variable("p"),
                crate::kernel::program_expression::int32_literal(0),
            ),
            crate::kernel::program_expression::int32_literal(7),
        ),
    )
    .with_resource_summary(vec![uninitialized_cell_spec()], Vec::new())
    .with_contract(
        Vec::new(),
        Vec::new(),
        vec![MemorySegment::new(
            crate::kernel::program_expression::variable("p"),
            crate::kernel::program_expression::int32_literal(0),
            crate::kernel::program_expression::int32_literal(1),
        )],
        Vec::new(),
        true,
    );
    let paths = apply(function, &caller_state(&pointer), &pointer);
    assert!(matches!(
        paths.as_slice(),
        [FunctionPath {
            outcome: FunctionOutcome::Return { .. },
            ..
        }]
    ));
}

fn aliased_byte_output_fixture(
    size: u32,
    initialized_output: bool,
) -> (ExecutionState, ProgramFunction, PureFactContext, Address) {
    let word = SymbolicMemory::local_pointer("output-word");
    let alias = Address::symbolic(Variable(987_000));
    let mut memory =
        SymbolicMemory::new().with_declared_scalar_block(word.base.clone(), 4, ProgramType::UInt32);
    let mut assumptions = PureFactContext::new();
    let mut previous = alias.clone();
    for i in 0..size {
        let next = Address::symbolic(Variable(987_001 + u64::from(i)));
        assumptions = assumptions.assume_condition_field(
            StoredConditionTerm::address_equal(&previous, &next.clone()),
            true,
        );
        previous = next;
        memory = memory.with_block(format!("unrelated-output-{i}"), 4);
    }
    assumptions = assumptions.assume_condition_field(
        StoredConditionTerm::address_equal(&previous, &word.clone()),
        true,
    );
    let segment = MemorySegment::new(
        crate::kernel::program_expression::variable("p"),
        crate::kernel::program_expression::int32_literal(0),
        crate::kernel::program_expression::int32_literal(4),
    )
    .with_element_width(1);
    let function = program_function(
        ProgramType::Void,
        "fill_alias",
        vec![program_parameter("p", ProgramType::UInt8.ptr())],
        ProgramStatement::Skip,
    )
    .with_resource_summary(
        vec![
            ResourceSpec::owned_memory(segment.clone().with_uninitialized(true))
                .with_role(ResourceTransferRole::Consume),
        ],
        vec![
            ResourceSpec::owned_memory(segment.with_uninitialized(!initialized_output))
                .with_role(ResourceTransferRole::Produce),
        ],
    );
    let state = ExecutionState::new().with_memory(memory).with_local(
        "p",
        ProgramValue::typed_pointer(alias, ProgramType::UInt8.ptr()),
    );
    (state, function, assumptions, word)
}

#[test]
fn byte_output_initializes_the_concrete_storage_held_through_an_alias() {
    let _session = crate::kernel::VerificationSession::enter();
    for initialized in [false, true] {
        let (state, function, assumptions, word) = aliased_byte_output_fixture(8, initialized);
        // This producer receives post-havoc memory. It records initialization
        // only for initialized outputs; call-level stale-word controls exercise
        // the earlier invalidation of the caller's previous contents.
        let mut facts = ExecutionFacts::new();
        let mut budget = ExecutionBudget::new();
        budget.install_program_byte_order(ByteOrder::Little);
        let mut post_state = state.clone();
        let (_, words, _) = initialize_produced_memory(
            &state,
            &state,
            function.contract_interface(),
            &ResourceContext::new(),
            &mut post_state,
            &assumptions,
            &mut budget,
            false,
        )
        .unwrap()
        .unwrap();
        // The call's exit takes the staged initialization; the produced
        // words' equations are made there.
        post_state.complete_staged_memory();
        produced_word_equations(&post_state, &words, &mut facts, &budget);
        assert_eq!(
            post_state.memory().has_initialized_bytes_at(&word, 4),
            initialized
        );
        assert_eq!(facts.len(), usize::from(initialized));
    }
}

/// `t: T` is written. A call takes some bytes of it and hands them back
/// unwritten through its result, which the caller may know equals `&t`, then
/// or later.
#[test]
fn unwritten_bytes_returned_through_a_result_leave_the_taken_value_partial() {
    let _session = crate::kernel::VerificationSession::enter();
    let algebraic_type = crate::kernel::AlgebraicType::parameter("T".into());
    let ty = ProgramType::Parameter(crate::kernel::TypeParameterName::of(&algebraic_type));
    let start = SymbolicMemory::local_pointer("whole");
    let result = Address::symbolic(Variable(987_100));
    let size = crate::kernel::test_terms::int32_var(Variable(987_101));
    let whole =
        MemoryRange::new_with_element_width(start.clone(), &KernelTerm::int32_literal(0), &size, 1);
    let first = MemoryRange::new_with_element_width(
        start.clone(),
        &KernelTerm::int32_literal(0),
        &KernelTerm::int32_literal(8),
        1,
    );
    let equal = PureFactContext::new()
        .assume_condition_field(StoredConditionTerm::address_equal(&result, &start), true);
    let mut wrong = Vec::new();
    for (at, end) in [(0, 8), (0, 1), (3, 4), (8, 16), (100, 101)] {
        for (stated, assumptions) in [(true, equal.clone()), (false, PureFactContext::new())] {
            for returned_as in ["p", "result"] {
                let memory = SymbolicMemory::new()
                    .with_classed_scalar_block(
                        start.base.clone(),
                        crate::kernel::ABSTRACT_VALUE_WIDTH,
                        ty,
                        None,
                    )
                    .with_initialized_object(&start, 8);
                let segment = |name: &str| {
                    MemorySegment::new(
                        crate::kernel::program_expression::variable(name),
                        crate::kernel::program_expression::int32_literal(at),
                        crate::kernel::program_expression::int32_literal(end),
                    )
                    .with_element_width(1)
                };
                let function = program_function(
                    ProgramType::Void,
                    "give",
                    vec![
                        program_parameter("p", ProgramType::UInt8.ptr()),
                        program_parameter("result", ProgramType::UInt8.ptr()),
                    ],
                    ProgramStatement::Skip,
                )
                .with_resource_summary(
                    vec![
                        ResourceSpec::owned_memory(segment("p"))
                            .with_role(ResourceTransferRole::Consume),
                    ],
                    vec![
                        ResourceSpec::owned_memory(segment(returned_as).with_uninitialized(true))
                            .with_role(ResourceTransferRole::Produce),
                    ],
                );
                let state = ExecutionState::new()
                    .with_memory(memory)
                    .with_local(
                        "p",
                        ProgramValue::typed_pointer(start.clone(), ProgramType::UInt8.ptr()),
                    )
                    .with_local(
                        "result",
                        ProgramValue::typed_pointer(result.clone(), ProgramType::UInt8.ptr()),
                    );
                let taken = MemoryRange::new_with_element_width(
                    start.clone(),
                    &KernelTerm::int32_literal(at),
                    &KernelTerm::int32_literal(end),
                    1,
                );
                let mut budget = ExecutionBudget::new();
                budget.install_program_byte_order(ByteOrder::Little);
                // The step of the call that takes the bytes, which this or a
                // later call then returns.
                let memory = state.memory().clone().with_bounded_call_memory_havoc(
                    Variable(987_102),
                    std::slice::from_ref(&taken),
                    &assumptions,
                    None,
                    None,
                    with_consumed_bytes(None, std::slice::from_ref(&taken), true).as_ref(),
                    &[],
                    None,
                    None,
                );
                let mut post_state = state.clone().with_memory(memory);
                let _ = initialize_produced_memory(
                    &state,
                    &state,
                    function.contract_interface(),
                    &ResourceContext::new(),
                    &mut post_state,
                    &assumptions,
                    &mut budget,
                    false,
                )
                .unwrap()
                .unwrap();
                post_state.complete_staged_memory();
                // The first bytes stay written when only later ones were taken.
                let kept = call_initialization::memory_range_is_initialized(
                    post_state.memory(),
                    &post_state.memory_point(),
                    &first,
                    None,
                    None,
                    &assumptions,
                );
                assert!(at < 8 || kept, "{at}..{end} as {returned_as}, {stated}");
                // The caller may learn the equality after the call.
                for (learned, now) in [(false, &assumptions), (true, &equal)] {
                    if call_initialization::memory_range_is_initialized(
                        post_state.memory(),
                        &post_state.memory_point(),
                        &whole,
                        None,
                        None,
                        now,
                    ) {
                        wrong.push(format!(
                            "{at}..{end} as {returned_as}, equality stated: {stated}, learned: {learned}"
                        ));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "still counted as written: {wrong:#?}");
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/functions/verified_call_initialization_tests.rs");
}
