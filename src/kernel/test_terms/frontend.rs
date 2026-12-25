//! Test support for frontend regressions that inspect a private kernel
//! representation. The caller supplies a parsed input or renders an actual
//! kernel result. Neither the parser nor the renderer belongs in the kernel.

use crate::kernel::*;

pub use crate::kernel::mutexes::direct_loop_guard_tests::direct_loop_guard_clause;

pub fn assert_static_table_cells(function: &ProgramFunction) {
    let array = &function.static_arrays()[0];
    let contents = array.initial_values();
    assert_eq!(contents.explicit_elements().len(), 3);
    assert!(!contents.has_default_elements());
    let state = initialize_program_function_globals(&ExecutionState::new(), function);
    let table = SymbolicMemory::static_pointer(function.name(), array.kernel_name().clone());
    let cells = &state.memory().cells;
    assert_eq!(cells.runs_in_block(&table.base).count(), 0);
    for index in 0..3u32 {
        assert!(
            cells
                .concrete()
                .contains_key(&table.offset_by_bytes(index * 8)),
            "element {index} is a cell"
        );
    }
}

/// `binding` is a static array of `function`. Its address needs no storage in
/// the state; a step through its bytes needs the block's size.
pub fn assert_static_array_decay(function: &ProgramFunction, binding: &BindingName) {
    let unallocated = ExecutionState::new();
    let allocated = initialize_program_function_globals(&unallocated, function);
    let base = ProgramExpression::Variable(binding.clone());
    let bytes = ProgramExpression::Cast {
        expression: Box::new(base.clone()),
        target_type: ProgramType::UInt8.ptr(),
        integer_mode: IntegerCastMode::Standard,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    };
    for (state, expression, offset) in [
        (&unallocated, base, 0),
        (&unallocated, bytes.clone(), 0),
        (
            &allocated,
            ProgramExpression::Add(
                Box::new(bytes),
                Box::new(ProgramExpression::value(crate::kernel::int32(4))),
            ),
            4,
        ),
    ] {
        let paths = crate::kernel::eval::evaluate_expression_value_paths(
            state,
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert_eq!(paths.len(), 1);
        let ExpressionOutcome::Value(value) = &paths[0].outcome else {
            panic!("{expression:?}: {:?}", paths[0].outcome);
        };
        let native = value.native();
        let ProgramValue::Pointer(pointer) = native.as_ref() else {
            panic!("a static array must decay to its address: {native:?}");
        };
        assert_eq!(
            pointer.address().base,
            SymbolicMemory::global_pointer(binding).base
        );
        assert_eq!(pointer.address().offset, AddressOffset::constant(offset));
    }
}

pub fn recovered_wide_word_diagnostic() -> ReadResolutionDiagnostic {
    let field = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(128));
    let parent = Address::symbolic(Variable(9_880_501));
    let alias = Address::symbolic(Variable(9_880_502));
    let equality = Proposition::condition_is(
        StoredConditionTerm::address_equal(&parent.clone(), &alias.clone()),
        true,
    );
    let context = PureFactContext::new().assume_proposition(equality);
    let stored = crate::kernel::test_terms::numeric_address(
        &parent,
        crate::kernel::AddressObjectClass::NONE,
    );
    let wanted =
        crate::kernel::test_terms::numeric_address(&alias, crate::kernel::AddressObjectClass::NONE);
    assert_ne!(stored, wanted);
    assert!(context.equality_graph.are_uint64_equal(&stored, &wanted));
    let state = ExecutionState::new();
    let state = state.clone().with_memory(
        state.memory().clone().store(
            field.clone(),
            ProgramValue::UInt64(
                RetainedUInt64::from_operator_result(stored)
                    .expect("explicit UInt64 address projection"),
            ),
        ),
    );
    let shared_read =
        crate::kernel::KernelMemoryRead::at(state.program_point().for_exact_read(), &field)
            .scalar_operand(MachineIntegerType::Int64, LoadKind::Bits64);
    let shared_wanted = wanted.with_machine_observation_type(MachineIntegerType::Int64);
    let left = &shared_read;
    let right = &shared_wanted;
    let exports = KernelTermExport::machine_export_count();
    assert!(wide_read_has_recorded_value(left, right, &context));
    assert!(wide_read_has_recorded_value(right, left, &context));
    let (proved, diagnostics) = capture_read_resolutions(|| {
        wide_read_has_recorded_value(left, right, &PureFactContext::new())
    });
    assert!(!proved);
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(
        diagnostics[0].expected,
        StoredMachineTerm::from_root(wanted.clone()).unwrap(),
    );
    assert!(!shared_read.has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let read = crate::kernel::test_terms::read_root(
        MachineIntegerType::UInt64,
        state.program_point(),
        field.clone(),
        LoadKind::Bits64,
    );
    assert!(wide_read_has_recorded_value(&read, &wanted, &context));
    assert!(wide_read_has_recorded_value(&wanted, &read, &context));
    let (proved, diagnostics) = capture_read_resolutions(|| {
        wide_read_has_recorded_value(&read, &wanted, &PureFactContext::new())
    });
    assert!(!proved);
    assert_eq!(diagnostics.len(), 1);
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.reason, "a store of the whole cell");
    assert!(diagnostic.recovered.is_some());
    assert!(!diagnostic.equal);
    assert_eq!(
        diagnostic.expected,
        StoredMachineTerm::from_root(wanted.clone()).unwrap(),
    );
    let selected = KernelTerm::scalar_read_descriptor(
        MachineIntegerType::Int64,
        &state.program_point(),
        &field,
        LoadKind::Bits64,
    )
    .unwrap();
    assert_eq!(
        diagnostic.query,
        StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [&selected, &wanted].map(MachineOperandView::Shared),
        ),
    );
    assert_eq!(diagnostic.version.as_ref(), Some(&diagnostic.producer));
    assert!(wide_read_has_recorded_value(&read, &wanted, &context));
    diagnostics.into_iter().next().unwrap()
}
