use super::*;

#[test]
fn string_literal_objects_do_not_create_local_bindings() {
    let id = StringLiteralId::new("literal_object", 0);
    let function = program_function(
        ProgramType::Void,
        "literal_object",
        vec![],
        ProgramStatement::Skip,
    )
    .with_string_literals(vec![StringLiteral::new(id.clone(), b"ok\0".to_vec())]);
    let state = initialize_program_function_globals(&ExecutionState::new(), &function);
    assert!(state.locals.is_empty());
    let stored = state.literal_values.get(&id).expect("literal object");
    let pointer = stored.pointer().unwrap().address();
    assert!(state.memory().is_read_only_block(&pointer.base));
    assert_eq!(
        state.memory().block_allocation_size(&pointer.base),
        Some(&crate::kernel::AllocationSize::int32(3u32))
    );
    let expression = ProgramExpression::StringLiteral(id);
    let paths = crate::kernel::eval::evaluate_expression_value_paths(
        &state,
        &expression,
        &PureFactContext::default(),
        &mut ExecutionBudget::for_new_execution(),
    )
    .unwrap();
    let ExpressionOutcome::Value(value) = &paths[0].outcome else {
        panic!("literal value")
    };
    assert_eq!(value.shared(), stored.shared());
}

#[test]
fn a_literal_span_is_checked_in_the_selected_memory() {
    let id = StringLiteralId::new("literal_span", 0);
    let pointer = SymbolicMemory::string_literal_pointer(&id, b"ok\0");
    let memory = SymbolicMemory::new().with_read_only_block(pointer.base.clone(), 3);
    use crate::kernel::test_terms as t;
    let bytes = t::int32_var(Variable(92_001));
    let facts = PureFactContext::new()
        .assume_condition_field(
            t::conditions::signed_less_equal(t::int32_literal(0), bytes.clone()),
            true,
        )
        .assume_condition_field(
            t::conditions::signed_less_equal(bytes.clone(), t::int32_literal(3)),
            true,
        );
    let stored_bytes = t::stored(bytes);
    assert!(facts.proves_memory_loadable(&memory, &Default::default(), &pointer, &stored_bytes));
    assert!(!facts.proves_memory_loadable(
        &SymbolicMemory::new(),
        &Default::default(),
        &pointer,
        &stored_bytes
    ));
    assert!(!facts.proves_memory_loadable(
        &memory,
        &Default::default(),
        &pointer.offset_by_bytes(3),
        &1u32.into()
    ));
    let alias = Address::symbolic(Variable(92_002));
    let facts = facts.assume_condition_field(
        StoredConditionTerm::address_equal(&alias.clone(), &pointer.clone()),
        true,
    );
    assert!(facts.proves_memory_loadable(&memory, &Default::default(), &alias, &stored_bytes));

    let wide = t::uint64_var(Variable(92_003));
    let facts = facts.assume_condition_field(
        t::conditions::uint64_less_equal(wide.clone(), t::uint64_literal(3)),
        true,
    );
    let wide = t::stored(wide);
    assert!(facts.proves_native_memory_loadable(&memory, &Default::default(), &pointer, &wide));
    assert!(!facts.proves_native_memory_loadable(
        &SymbolicMemory::new(),
        &Default::default(),
        &pointer,
        &wide
    ));
}

mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/functions/literal_objects.rs");
}

#[test]
fn literal_storage_uses_exact_byte_extents_including_empty() {
    for bytes in [b"".as_slice(), b"a\0b", "é".as_bytes()] {
        let id = StringLiteralId::new("exact", 0);
        let function = program_function(ProgramType::Void, "exact", vec![], ProgramStatement::Skip)
            .with_string_literals(vec![StringLiteral::from_bytes(id.clone(), bytes.to_vec())]);
        let state = initialize_program_function_globals(&ExecutionState::new(), &function);
        let base = &state
            .literal_values
            .get(&id)
            .unwrap()
            .pointer()
            .unwrap()
            .address()
            .base;
        assert!(state.memory().is_read_only_block(base));
        assert_eq!(
            state.memory().block_allocation_size(base),
            Some(&crate::kernel::AllocationSize::int32(bytes.len() as u32))
        );
    }
}

/// The interval ends just after the length. A different index, an
/// overflowing bound or an offset past the object supplies no such proof.
#[test]
fn literal_defined_interval_checks_the_offset_bound_and_binder() {
    use crate::kernel::literal_bytes::check;
    use crate::kernel::test_terms as t;
    use SpecExpression as E;
    use SpecIntegerExpression as I;
    use SpecProposition as P;

    let _session = crate::kernel::VerificationSession::enter();
    let k = Variable(117_703);
    let ty = MachineIntegerType::UInt64;
    let clause = |index| P::ForAllMachineInteger {
        variable: k,
        name: "k".into(),
        integer_type: ty,
        written_range: false,
        body: Box::new(P::Implies(
            Box::new(P::IntegerComparison {
                left: I::Term(IntegerTerm::Machine(t::shared_machine(ty, t::uint64_var(k))).into()),
                operator: IntegerComparisonOperator::LessThan,
                right: I::FromMachine(Box::new(E::Add(
                    Box::new(E::ProgramExpression(ProgramExpression::Variable(
                        "n".into(),
                    ))),
                    Box::new(E::uint64_literal(1)),
                ))),
            }),
            Box::new(P::OperationDefined(E::MemoryLoad {
                point: SpecPoint::Current,
                value_type: ProgramType::UInt8,
                exact: false,
                pointer: Box::new(E::PointerOffset {
                    pointer: Box::new(E::ProgramExpression(ProgramExpression::Variable(
                        "p".into(),
                    ))),
                    elements: Box::new(E::value(t::uint64_value(t::uint64_var(index)))),
                    byte_width: 1,
                }),
            })),
        )),
    };
    let address =
        SymbolicMemory::string_literal_pointer(&StringLiteralId::new("bytes", 0), b"ab\0");
    let state = |offset, n| {
        ExecutionState::new()
            .with_local(
                "p",
                ProgramValue::typed_pointer(
                    address.with_offset(AddressOffset::constant(offset)),
                    ProgramType::UInt8.ptr(),
                ),
            )
            .with_local("n", t::uint64_value(t::uint64_literal(n)))
    };
    let defined = clause(k);
    assert_eq!(check(&state(1, 1), &defined), Some(true));
    assert_eq!(check(&state(1, 2), &defined), Some(false));
    assert_eq!(check(&state(2, 0), &defined), Some(true));
    assert_eq!(check(&state(3, 0), &defined), Some(false));
    assert_eq!(check(&state(-1, 1), &defined), None);
    assert_eq!(check(&state(0, u64::MAX), &defined), None);
    assert_eq!(check(&state(0, 2), &clause(Variable(117_704))), None);
}
