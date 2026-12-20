use super::*;

#[test]
fn resource_case_arguments_bind_the_retained_match_at_entry() {
    use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport};

    let _session = crate::kernel::VerificationSession::enter();
    let ty = KernelType::Program(ProgramType::Int32);
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let matched = KernelMatch::new(
        ty.clone(),
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
            },
            KernelTerm::variable(ty, Variable(996_085)),
        )],
    )
    .unwrap()
    .into_term();
    let mut state = ExecutionState::new();
    state.locals.bind_logical_typed(
        "caller_word",
        ExecutionValue::Shared(matched.clone()),
        ProgramType::Int32,
    );
    let function = program_function(
        ProgramType::Int32,
        "check_word",
        vec![program_parameter("word", ProgramType::Int32)],
        program_return(crate::kernel::program_expression::variable("word")),
    );
    let exports = KernelTermExport::machine_export_count();
    let arm_outputs = KernelMatch::scalar_output_count();
    let argument = resource_case_argument(
        &state,
        &crate::kernel::program_expression::variable("caller_word"),
        &PureFactContext::new(),
        &mut ExecutionBudget::default(),
    )
    .unwrap()
    .unwrap();
    let entry = program_function_entry_state(&state, &function, &[argument]).unwrap();
    assert_eq!(entry.locals.get("word").unwrap().shared(), Some(&matched));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
}

fn storage_function(name: &str, globals: Vec<Global>) -> ProgramFunction {
    program_function(
        ProgramType::Int32,
        name,
        vec![],
        program_return(crate::kernel::program_expression::int32_literal(0)),
    )
    .with_global_variables(globals)
}

fn scalar_ownership(name: &str) -> ResourceFact {
    ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
        SymbolicMemory::global_pointer(name),
        0,
        1,
    ))
}

#[test]
fn static_declaration_preserves_a_cell_materialized_before_its_block() {
    let function =
        storage_function("increment", vec![]).with_static_variables(vec![StaticLocal::new(
            "calls",
            "calls",
            ProgramType::Int32,
            int32(5),
        )]);
    let pointer = SymbolicMemory::static_pointer("increment", "calls");
    let state =
        ExecutionState::new().with_memory(SymbolicMemory::new().store(pointer.clone(), int32(37)));
    assert!(!state.memory().has_block(&pointer.base));
    let initialized = initialize_program_function_globals(&state, &function);
    assert!(initialized.memory().has_block(&pointer.base));
    assert_eq!(
        initialized.memory().load(&pointer),
        ExpressionOutcome::Value(int32(37))
    );
    assert!(initialized.resources().facts().is_empty());
}

#[test]
fn ordinary_function_entry_does_not_restore_static_initializers() {
    let global = Global::new("state", ProgramType::Int32, int32(7));
    let function =
        storage_function("read", vec![global]).with_static_variables(vec![StaticLocal::new(
            "calls",
            "calls",
            ProgramType::Int32,
            int32(11),
        )]);

    let ordinary = initialize_program_function_globals(&ExecutionState::new(), &function);
    assert!(
        ordinary
            .memory()
            .has_block(&SymbolicMemory::global_pointer("state").base)
    );
    assert_ne!(
        ordinary
            .memory()
            .load(&SymbolicMemory::global_pointer("state")),
        ExpressionOutcome::Value(int32(7))
    );
    assert!(
        ordinary
            .memory()
            .has_block(&SymbolicMemory::static_pointer("read", "calls").base)
    );
    assert_ne!(
        ordinary
            .memory()
            .load(&SymbolicMemory::static_pointer("read", "calls")),
        ExpressionOutcome::Value(int32(11))
    );

    let startup =
        initialize_program_program_storage([function]).expect("no run limit is installed");
    assert_eq!(
        startup
            .memory()
            .load(&SymbolicMemory::global_pointer("state")),
        ExpressionOutcome::Value(int32(7))
    );
    assert_eq!(
        startup
            .memory()
            .load(&SymbolicMemory::static_pointer("read", "calls")),
        ExpressionOutcome::Value(int32(11))
    );
}

#[test]
fn startup_coalesces_declarations_and_calls_cannot_replenish_ownership() {
    let global = Global::new("state", ProgramType::Int32, int32(7));
    let left = storage_function("left", vec![global.clone()]);
    let right = storage_function("right", vec![global]);
    let startup = initialize_program_program_storage([left.clone(), right])
        .expect("no run limit is installed");
    let owned = scalar_ownership("state");
    let assumptions = PureFactContext::new();
    assert_eq!(startup.resources().facts().len(), 1);
    assert!(startup.resources().satisfies_fact(&owned, &assumptions));
    assert!(
        !initialize_program_function_globals(&ExecutionState::new(), &left)
            .resources()
            .satisfies_fact(&owned, &assumptions)
    );
    let consumed = startup
        .resources()
        .clone()
        .without_fact(&owned, &assumptions)
        .unwrap();
    assert!(
        consumed
            .clone()
            .without_fact(&owned, &assumptions)
            .is_none()
    );
    let state = startup.with_resource_context(consumed).with_memory(
        initialize_program_function_globals(&ExecutionState::new(), &left)
            .memory()
            .clone()
            .store(SymbolicMemory::global_pointer("state"), int32(19)),
    );
    let call = initialize_program_function_globals(&state, &left);
    assert!(!call.resources().satisfies_fact(&owned, &assumptions));
    assert_eq!(
        call.memory().load(&SymbolicMemory::global_pointer("state")),
        ExpressionOutcome::Value(int32(19))
    );
}

#[test]
fn startup_preserves_private_identities_and_const_permissions() {
    let left = storage_function(
        "left",
        vec![Global::new_with_kernel_name(
            "state",
            "left::state",
            ProgramType::Int32,
            int32(7),
        )],
    );
    let right = storage_function(
        "right",
        vec![
            Global::new_with_kernel_name("state", "right::state", ProgramType::Int32, int32(40))
                .with_constant(true),
        ],
    );
    let state =
        initialize_program_program_storage([left, right]).expect("no run limit is installed");
    let assumptions = PureFactContext::new();
    assert_eq!(state.resources().facts().len(), 2);
    assert!(
        state
            .resources()
            .satisfies_fact(&scalar_ownership("left::state"), &assumptions)
    );
    let readonly = scalar_ownership("right::state");
    assert!(!state.resources().satisfies_fact(&readonly, &assumptions));
    assert!(state.resources().satisfies_fact(
        &ResourceFact::View(readonly.resource().clone()),
        &assumptions
    ));
    assert!(!state.locals().contains_name("state"));
}

#[test]
fn startup_permission_partition_visits_scale_with_cells_and_blocks() {
    for count in [16u32, 64, 256] {
        let mut memory = SymbolicMemory::new();
        for index in 0..count {
            let pointer = SymbolicMemory::global_pointer(format!("state_{index}"));
            memory = memory
                .with_block(pointer.base.clone(), 4)
                .store(pointer, int32(7));
        }
        let mut visits = 0;
        let resources =
            initial_static_resources(&memory, || visits += 1).expect("no run limit is installed");
        assert_eq!(resources.facts().len(), count as usize);
        assert_eq!(visits, 4 * count);
    }
}

#[test]
fn startup_contract_cannot_be_packaged_as_an_ordinary_rule() {
    let function = storage_function("main", vec![])
        .with_program_entry()
        .with_contract(
            vec![],
            vec![],
            vec![],
            vec![FunctionContractClaim::body_safety()],
            true,
        );
    assert!(program_recursive_function_contract_hypothesis(function.clone()).is_none());
    assert!(program_external_function_rule(function).is_none());
}

#[test]
fn binding_program_entry_does_not_upgrade_literal_views_to_ownership() {
    let function = storage_function("main", vec![])
        .with_string_literals(vec![StringLiteral::new(
            StringLiteralId::new("main", 0),
            vec![b'x', 0],
        )])
        .with_program_entry();
    let startup =
        initialize_program_program_storage([function.clone()]).expect("no run limit is installed");
    let entry = initialize_program_function_globals(&startup, &function);
    assert_eq!(entry.resources().facts().len(), 1);
    assert!(entry.resources().facts()[0].is_view());
    let ordinary = initialize_program_function_globals(&ExecutionState::new(), &function);
    assert!(ordinary.resources().facts().is_empty());
}

#[test]
fn startup_includes_uncalled_local_statics_and_typed_arrays() {
    let left = storage_function("left", vec![]).with_static_variables(vec![StaticLocal::new(
        "state",
        "state",
        ProgramType::Int32,
        int32(3),
    )]);
    let right = storage_function("right", vec![]).with_static_variables(vec![StaticLocal::new(
        "state",
        "state",
        ProgramType::Int32,
        int32(5),
    )]);
    let array = storage_function("array", vec![]).with_global_arrays(vec![
        GlobalArray::new_with_kernel_name(
            "values",
            "values",
            ProgramType::UInt16,
            2,
            vec![uint16(7), uint16(9)],
        ),
    ]);
    let startup = initialize_program_program_storage([left, right, array])
        .expect("no run limit is installed");
    assert_eq!(startup.resources().facts().len(), 3);
    assert_eq!(
        startup
            .memory()
            .load(&SymbolicMemory::static_pointer("left", "state")),
        ExpressionOutcome::Value(int32(3))
    );
    assert_eq!(
        startup
            .memory()
            .load(&SymbolicMemory::static_pointer("right", "state")),
        ExpressionOutcome::Value(int32(5))
    );
    let owned = ResourceFact::own_memory(MemoryRange::new_with_element_width(
        SymbolicMemory::global_pointer("values"),
        OldMachineTerm::constant(0),
        OldMachineTerm::constant(2),
        2,
    ));
    assert!(
        startup
            .resources()
            .satisfies_fact(&owned, &PureFactContext::new())
    );
}

/// A zero of each global-array element type, for initializers the symbolic
/// entry below never reads.
fn zero_element(element_type: ProgramType) -> ProgramValue {
    match element_type {
        ProgramType::Int8 => int8(0),
        ProgramType::Int16 => int16(0),
        ProgramType::Int32 => int32(0),
        ProgramType::UInt8 => uint8(0),
        ProgramType::UInt16 => uint16(0),
        ProgramType::UInt32 => uint32(0),
        ProgramType::Int64 => ProgramValue::int64_literal(0),
        ProgramType::UInt64 => ProgramValue::uint64_literal(0),
        pointer => ProgramValue::typed_pointer(Address::null(), pointer),
    }
}

fn function_with_global_array(element_type: ProgramType, length: u32) -> ProgramFunction {
    storage_function("read", vec![]).with_global_arrays(vec![GlobalArray::new_with_kernel_name(
        "buf",
        "buf",
        element_type,
        length,
        ArrayContents::new(length, zero_element(element_type), []),
    )])
}

/// An ordinary function's entry declares a global array it has no
/// initializer authority over and leaves it without contents, whatever its
/// length: no cell, run or width record. A read of an element is its entry
/// load, the same term whichever entry memory it is read at, and a store into
/// the array writes that element alone.
#[test]
fn nested_array_storage_keeps_the_declaration_and_linearizes_only_cells() {
    let _session = crate::kernel::VerificationSession::enter();
    let row = ProgramType::Int32.array(3);
    let declared = row.array(2);
    let values = || ArrayContents::new(6, int32(0), [(5, int32(7))]);
    let function = storage_function("main", vec![])
        .with_global_arrays(vec![GlobalArray::new_with_kernel_name(
            "table",
            "table",
            row,
            2,
            values(),
        )])
        .with_static_arrays(vec![StaticArray::new("items", "items", row, 2, values())]);
    let entry = initialize_program_function_globals(&ExecutionState::new(), &function);
    for name in ["table", "items"] {
        assert_eq!(entry.locals().object_type(name), Some(declared));
        assert_eq!(entry.locals().array_object_element_type(name), Some(row));
        let (decayed, element) = entry.locals().array_object_value(name).unwrap();
        assert_eq!(element, row);
        assert_eq!(decayed.program_type(), row.ptr());
        assert_eq!(decayed.program_type().pointee_width(), Some(12));
        let variable = ProgramExpression::Variable(name.into());
        assert_eq!(
            crate::kernel::eval::program_expression_pointer_step_width(&entry, &variable),
            Some(12)
        );
        let address = ProgramExpression::AddressOf(Box::new(variable.clone()));
        assert_eq!(
            crate::kernel::eval::program_expression_pointer_step_width(&entry, &address),
            Some(24)
        );
        let cells = crate::kernel::program_expression::array_data(variable, ProgramType::Int32);
        assert_eq!(
            crate::kernel::eval::program_expression_pointer_step_width(&entry, &cells),
            Some(4)
        );
        let slot = entry.locals().slot(name).unwrap();
        assert_eq!(
            entry
                .memory()
                .block_size(&slot.base)
                .and_then(|size| size.as_const()),
            Some(24)
        );
    }
}

#[test]
fn a_symbolic_global_array_entry_holds_no_cells() {
    for element_type in [
        ProgramType::Int8,
        ProgramType::Int32,
        ProgramType::UInt8,
        ProgramType::UInt16,
        ProgramType::Int64,
        ProgramType::UInt64,
        ProgramType::Int32.ptr(),
        ProgramType::UInt8.ptr(),
    ] {
        for length in [1u32, 5, 64, 65, 300] {
            let _session = crate::kernel::VerificationSession::enter();
            let function = function_with_global_array(element_type, length);
            let entry = initialize_program_function_globals(&ExecutionState::new(), &function);
            let base = SymbolicMemory::global_pointer("buf");
            let width = element_type.byte_width();
            let slot = |index: u32| base.offset_by_bytes(index * width);
            assert!(entry.memory().has_block(&base.base));
            assert_eq!(
                entry.memory().cells.representation_len(),
                0,
                "{element_type:?}[{length}] holds no cell"
            );
            // Entering again from the entry state declares nothing new.
            let again = initialize_program_function_globals(&entry, &function);
            assert_eq!(again.memory(), entry.memory(), "{element_type:?}[{length}]");
            let stored = zero_element(element_type);
            let written = entry
                .memory()
                .clone()
                .store(slot(length - 1), stored.clone());
            assert_eq!(
                written.load(&slot(length - 1)),
                ExpressionOutcome::Value(stored)
            );
            if length > 1 {
                assert_eq!(
                    written.cells.representation_len(),
                    1,
                    "{element_type:?}[{length}]"
                );
            }
        }
    }
}

/// A fully listed static table stores element 0 as a cell like its
/// siblings. The C front end gives the element type's zero as its default,
/// never its first element's value, so no element leaves the list to be
/// seeded as a constant run of which it is the only live slot.
#[test]
fn a_fully_listed_static_table_stores_element_zero_as_a_cell_like_its_siblings() {
    let _session = crate::kernel::VerificationSession::enter();
    let functions = crate::languages::c::syntax::parse_functions(
        "char unit(int i) { static const char *const units[] = { \"a\", \"k\", \"M\" }; \
                            return units[i][0]; }",
    )
    .expect("a static string table should parse");
    let function = functions[0].to_kernel_function();
    let array = &function.static_arrays()[0];
    let contents = array.initial_values();
    assert_eq!(contents.explicit_elements().len(), 3);
    assert!(!contents.has_default_elements());
    let state = initialize_program_function_globals(&ExecutionState::new(), &function);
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

/// A function over a global `int32 buf[length] = {[2] = 7, [length - 1] = 3}`
/// (`const` when asked) and a static `uint8 counts[length] = {255}`.
fn function_with_initialized_arrays(length: u32, constant: bool) -> ProgramFunction {
    storage_function("main", vec![])
        .with_global_arrays(vec![
            GlobalArray::new_with_kernel_name(
                "buf",
                "buf",
                ProgramType::Int32,
                length,
                ArrayContents::new(length, int32(0), [(2, int32(7)), (length - 1, int32(3))]),
            )
            .with_constant(constant),
        ])
        .with_static_arrays(vec![StaticArray::new(
            "counts",
            "counts",
            ProgramType::UInt8,
            length,
            ArrayContents::new(length, uint8(0), [(0, uint8(255))]),
        )])
}

/// Program startup stores an initialized array's contents as one run of its
/// default with the written elements stored over it, and that leaves exactly
/// the cells, and the startup permissions, of storing every element one by
/// one in element order.
#[test]
fn an_initialized_array_at_startup_holds_exactly_the_per_element_stores() {
    for length in [4u32, 5, 64, 65, 300] {
        let function = function_with_initialized_arrays(length, false);
        let startup = initialize_program_program_storage([function.clone()])
            .expect("no run limit is installed");
        let mut reference = SymbolicMemory::new();
        let mut per_element =
            |pointer: Address, element_type: ProgramType, contents: &ArrayContents| {
                reference = reference.clone().with_block_or_read_only(
                    pointer.base.clone(),
                    length * element_type.byte_width(),
                    false,
                );
                for index in 0..length {
                    reference = reference.clone().store(
                        pointer.offset_by_bytes(index * element_type.byte_width()),
                        contents.value_at(index).clone(),
                    );
                }
            };
        per_element(
            SymbolicMemory::global_pointer("buf"),
            ProgramType::Int32,
            function.global_arrays()[0].initial_values(),
        );
        per_element(
            SymbolicMemory::static_pointer("main", "counts"),
            ProgramType::UInt8,
            function.static_arrays()[0].initial_values(),
        );
        assert_eq!(
            startup.memory().cells.logical(),
            reference.cells.logical(),
            "[{length}] holds the per-element cells"
        );
        assert!(
            startup.memory().cells.representation_len() <= 5,
            "[{length}] is two runs and three written cells"
        );
        assert_eq!(
            startup.resources().facts(),
            initial_static_resources(&reference, || {})
                .expect("no run limit is installed")
                .facts(),
            "[{length}] partitions its storage as the per-element cells do"
        );
    }
}

/// `struct node { int32 key; uint8 tag; int32 *next; int32 pair[2]; }`,
/// with `wide` extra bytes of inline array when asked for one.
fn node_layout(wide: u32) -> AggregateLayout {
    let mut fields = vec![
        AggregateField::new("key", 0, ProgramType::Int32),
        AggregateField::new("tag", 4, ProgramType::UInt8),
        AggregateField::new("next", 8, ProgramType::Int32.ptr()),
        AggregateField::new("pair", 16, ProgramType::Int32.array(2)),
    ];
    if wide > 0 {
        fields.push(AggregateField::new(
            "bytes",
            24,
            ProgramType::UInt8.array(wide),
        ));
    }
    AggregateLayout::new((24 + wide).next_multiple_of(8), 8, fields)
        .with_record(Some(ProgramType::struct_type("node")))
}

/// A global `struct node pool[length]` writing element 2's key and the last
/// element's `pair[1]`, and a static local `slots[length]` writing element
/// 0's tag.
fn function_with_aggregate_arrays(length: u32, wide: u32, constant: bool) -> ProgramFunction {
    let size = node_layout(wide).size_bytes();
    storage_function("main", vec![])
        .with_global_aggregate_arrays(vec![
            GlobalAggregateArray::new(
                "pool",
                "pool",
                node_layout(wide),
                length,
                vec![
                    AggregateInitializer::new(2 * size, int32(7)),
                    AggregateInitializer::new((length - 1) * size + 20, int32(3)),
                ],
            )
            .with_constant(constant),
        ])
        .with_static_aggregate_arrays(vec![StaticAggregateArray::new(
            "slots",
            "slots",
            node_layout(wide),
            length,
            vec![AggregateInitializer::new(4, uint8(255))],
        )])
}

/// Program startup stores an array of structs as one zero run per field
/// with the written fields stored over them, and that leaves exactly the
/// cells of zeroing every element's fields one by one and then storing the
/// written fields, with startup permissions owning the same bytes. An
/// inline array field longer than the struct count is one run per struct
/// instead.
#[test]
fn an_aggregate_array_at_startup_holds_exactly_the_per_field_stores() {
    for (length, wide) in [(3u32, 0u32), (4, 0), (5, 12), (12, 8), (65, 0), (3, 100)] {
        let function = function_with_aggregate_arrays(length, wide, false);
        let startup = initialize_program_program_storage([function.clone()])
            .expect("no run limit is installed");
        let layout = node_layout(wide);
        let mut reference = SymbolicMemory::new();
        for (pointer, initializers) in [
            (
                SymbolicMemory::global_pointer("pool"),
                function.global_aggregate_arrays()[0].initializers(),
            ),
            (
                SymbolicMemory::static_pointer("main", "slots"),
                function.static_aggregate_arrays()[0].initializers(),
            ),
        ] {
            reference = reference.clone().with_block_or_read_only(
                pointer.base.clone(),
                length * layout.size_bytes(),
                false,
            );
            for element in 0..length {
                reference = zero_aggregate_fields(
                    reference,
                    &pointer.offset_by_bytes(element * layout.size_bytes()),
                    &layout,
                );
            }
            reference = initialize_aggregate_fields(reference, &pointer, initializers);
        }
        assert_eq!(
            startup.memory().cells.logical(),
            reference.cells.logical(),
            "[{length} x {wide}] holds the per-field cells"
        );
        // The per-field cells partition each block by cell width, a range
        // per field per element; the runs' periodic block is one range of
        // struct-sized elements. Both own exactly the same bytes.
        let per_field =
            initial_static_resources(&reference, || {}).expect("no run limit is installed");
        assert_eq!(
            owned_bytes(startup.resources()),
            owned_bytes(&per_field),
            "[{length} x {wide}] owns the bytes the per-field cells own"
        );
        if wide == 0 && length > 1 {
            assert_eq!(
                startup.resources().facts().len(),
                2,
                "[{length}] each array of structs is one range"
            );
        }
    }
}

/// Every block's owned bytes, as ascending disjoint half-open intervals.
fn owned_bytes(resources: &ResourceContext) -> BTreeMap<AddressBase, Vec<(i64, i64)>> {
    let mut bytes = BTreeMap::<AddressBase, Vec<(i64, i64)>>::new();
    for fact in resources.facts() {
        let range = fact
            .memory_own_range()
            .expect("startup permissions own memory");
        let crate::kernel::OffsetView::Constant(offset) =
            crate::kernel::OffsetTree::view(&range.base().offset)
        else {
            panic!("startup ranges have constant bases");
        };
        let width = i64::from(range.element_width());
        let (Some(start), Some(end)) = (range.start().as_const(), range.end().as_const()) else {
            panic!("startup ranges have constant bounds");
        };
        bytes.entry(range.base().base.clone()).or_default().push((
            offset + i64::from(start) * width,
            offset + i64::from(end) * width,
        ));
    }
    for intervals in bytes.values_mut() {
        intervals.sort_unstable();
        let mut merged: Vec<(i64, i64)> = Vec::new();
        for (low, high) in intervals.drain(..) {
            match merged.last_mut() {
                Some((_, end)) if *end == low => *end = high,
                _ => merged.push((low, high)),
            }
        }
        *intervals = merged;
    }
    bytes
}

/// An ordinary function's entry leaves a symbolic array of structs, global
/// or static, without contents, whatever its length.
#[test]
fn a_symbolic_aggregate_array_at_function_entry_holds_no_cells() {
    for length in [1u32, 2, 5, 64, 65] {
        let _session = crate::kernel::VerificationSession::enter();
        let function = function_with_aggregate_arrays(length, 0, false);
        let entry = initialize_program_function_globals(&ExecutionState::new(), &function);
        for pointer in [
            SymbolicMemory::global_pointer("pool"),
            SymbolicMemory::static_pointer("main", "slots"),
        ] {
            assert!(entry.memory().has_block(&pointer.base), "[{length}]");
        }
        assert_eq!(entry.memory().cells.representation_len(), 0, "[{length}]");
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/functions/program_entry_tests.rs");
}

#[test]
fn function_static_storage_is_installed_as_one_region() {
    let global = Global::new("state", ProgramType::Int32, int32(7));
    let function =
        storage_function("read", vec![global]).with_string_literals(vec![StringLiteral::new(
            StringLiteralId::new("read", 0),
            b"ok\0".to_vec(),
        )]);
    let start = ExecutionState::new().begin_function_entry_memory();
    let entry = initialize_program_function_globals(&start, &function);
    let [from] = &*entry.path_link().predecessors() else {
        panic!("a function's static storage reaches one new point");
    };
    assert_eq!(from.id(), start.program_point_id());
    // Storage the state already holds adds no point.
    let again = initialize_program_function_globals(&entry, &function);
    assert_eq!(again.program_point_id(), entry.program_point_id());
}

#[test]
fn a_callees_static_storage_is_installed_at_its_callers_entry_without_binding() {
    let callee = storage_function(
        "callee",
        vec![Global::new("other", ProgramType::Int32, int32(3))],
    )
    .with_string_literals(vec![StringLiteral::new(
        StringLiteralId::new("callee", 0),
        b"hi\0".to_vec(),
    )]);
    let caller = storage_function("caller", vec![])
        .with_callee_static_storage(vec![callee.static_storage_only()]);
    let start = ExecutionState::new().begin_function_entry_memory();
    let entry = initialize_program_function_globals(&start, &caller);
    let [from] = &*entry.path_link().predecessors() else {
        panic!("a caller's and its callees' static storage reach one new point");
    };
    assert_eq!(from.id(), start.program_point_id());
    assert!(
        entry
            .memory()
            .has_block(&SymbolicMemory::global_pointer("other").base)
    );
    assert!(!entry.locals.contains_name("other"));
    assert!(entry.literal_values.is_empty());
    assert!(entry.resources().facts().is_empty());
    // The callee's entry, built at a call, finds its storage in place.
    let call = initialize_callee_globals(&entry, &callee);
    assert_eq!(call.program_point_id(), entry.program_point_id());
}
