use super::*;
use crate::kernel::test_terms::{int32_fold, int32_literal, int32_read, view};

#[test]
fn external_displacements_and_heap_indexes_use_only_their_selected_storage() {
    let _session = crate::kernel::VerificationSession::enter();
    let parameter = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(38_151)),
    );
    let other_parameter = parameter.with_offset(AddressOffset::variable(Variable(38_152)));
    let heap = Address::new(AddressBase::Heap(38_153), AddressOffset::constant(0));
    let start =
        ExecutionState::new().with_memory(SymbolicMemory::new().with_block(heap.base.clone(), 8));
    let store = |state: &ExecutionState, address: &Address, bits| {
        state.clone().with_memory(state.memory().clone().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(bits),
        ))
    };
    let p_written = store(&start, &parameter, 1);
    let h_written = store(&p_written, &heap, 2);
    let sibling = parameter.offset_by_bytes(4);
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let mut state = h_written.clone();
        for bits in 0..count {
            state = store(&state, &sibling, bits);
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let point = state.program_point();
            for (address, written) in [(&parameter, &p_written), (&heap, &h_written)] {
                assert_eq!(
                    point
                        .indexed_integer_version(address, LoadKind::Int32)
                        .and_then(|source| source.read_version_id()),
                    written.program_point_id(),
                );
            }
            assert!(
                point
                    .indexed_integer_version(&other_parameter, LoadKind::Int32)
                    .is_none()
            );
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );

    let aliased = store(&h_written, &other_parameter, 3);
    assert!(
        aliased
            .program_point()
            .indexed_integer_version(&parameter, LoadKind::Int32)
            .is_none()
    );
    assert!(
        aliased
            .program_point()
            .indexed_integer_version(&heap, LoadKind::Int32)
            .is_some()
    );

    let symbolic_heap = heap.with_offset(parameter.offset.clone());
    let indexed = store(&h_written, &symbolic_heap, 4);
    let point = indexed.program_point();
    assert!(
        point
            .indexed_integer_version(&heap, LoadKind::Int32)
            .is_none()
    );
    assert_eq!(
        point
            .indexed_integer_version(&symbolic_heap, LoadKind::Int32)
            .and_then(|source| source.read_version_id()),
        indexed.program_point_id(),
    );
}

#[test]
fn sealed_batch_read_lookup_ignores_the_number_of_effects() {
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let first = slot();
        let second = first.offset_by_bytes(4);
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(first.base.clone(), 4 * (count + 1)));
        let written = stored(&start, 7);
        let mut memory = written.memory().clone();
        for index in 1..=count {
            memory = memory.store(
                first.offset_by_bytes(index * 4),
                crate::kernel::test_terms::int32_literal_value(index),
            );
        }
        let (sealed, seal_work) = crate::instrumentation::measure_deterministic_work(|| {
            written.clone().with_memory(memory)
        });
        let ((older, newer), read_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                let point = sealed.program_point();
                (
                    point
                        .indexed_integer_version(&first, LoadKind::Int32)
                        .unwrap(),
                    point
                        .indexed_integer_version(&second, LoadKind::Int32)
                        .unwrap(),
                )
            });
        assert_eq!(older.read_version_id(), written.program_point_id());
        assert_eq!(newer.read_version_id(), sealed.program_point_id());
        assert_eq!(
            newer
                .indexed_integer_store_value()
                .and_then(|value| value.written_integer_constant(MachineIntegerType::Int32))
                .map(|constant| constant.bits()),
            Some(1)
        );
        samples.push((count, seal_work, read_work));
    }
    assert!(
        samples.iter().all(|&(count, seal, read)| {
            seal <= samples[0].1 + count as usize * 32 && read == samples[0].2
        }),
        "{samples:?}"
    );
}

#[test]
fn joining_one_changed_cell_uses_shared_index_branches() {
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = slot();
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(slot.base.clone(), 4 * (count + 1)));
        let mut memory = start.memory().clone();
        for index in 0..count {
            memory = memory.store(
                slot.offset_by_bytes(4 * index),
                crate::kernel::test_terms::int32_literal_value(index),
            );
        }
        let mut current = start.with_memory(memory);
        let original = current.program_point_id();
        let changed = slot.offset_by_bytes(4 * count);
        for _ in 0..8 {
            let write = |value| {
                current.clone().with_memory(current.memory().clone().store(
                    changed.clone(),
                    crate::kernel::test_terms::int32_literal_value(value),
                ))
            };
            let left = write(1);
            let right = write(2);
            let mut joined = left.clone();
            let ((), work) = crate::persistent::measure_persistent_work(|| {
                joined.join_program_points(&left, &right, current.path_link());
            });
            assert_eq!(
                joined
                    .program_point()
                    .indexed_integer_version(&slot, LoadKind::Int32)
                    .and_then(|point| point.read_version_id()),
                original
            );
            assert!(
                joined
                    .program_point()
                    .indexed_integer_version(&changed, LoadKind::Int32)
                    .is_none()
            );
            samples.push((count, work));
            current = joined;
        }
    }
    assert!(
        samples
            .iter()
            .all(|&(_, work)| work <= 8 * samples[0].1 + 32),
        "{samples:?}"
    );
}

#[test]
fn sealing_checked_footprints_ignores_cells_in_untouched_objects() {
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = slot();
        let target = Address::new("local:target".into(), AddressOffset::constant(0));
        let start = ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block(slot.base.clone(), 4 * count)
                .with_block(target.base.clone(), 4),
        );
        let mut memory = start.memory().clone();
        for index in 0..count {
            memory = memory.store(
                slot.offset_by_bytes(4 * index),
                crate::kernel::test_terms::int32_literal_value(index),
            );
        }
        let written = start.with_memory(memory);
        let original = written.program_point_id();
        let ranges = [crate::kernel::test_terms::int32_literal_range(target, 0, 1)];
        let mut call_memory = written.memory().clone().with_call_memory_havoc(
            Variable(38_131),
            &ranges,
            &PureFactContext::new(),
            None,
        );
        let mut loop_memory = written
            .memory()
            .clone()
            .with_loop_memory_havoc_preserving_borrows(
                Variable(38_132),
                &std::collections::BTreeSet::from([slot.base.clone()]),
                Some(&ranges),
                None,
            );
        // Measure sealing the already prepared effects, including the indexed
        // lookup. Building the legacy memory views is a separate operation.
        let call_steps = call_memory.pending_steps.take();
        let loop_steps = loop_memory.pending_steps.take();
        let call_view = intern_memory_ref(&call_memory);
        let loop_view = intern_memory_ref(&loop_memory);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let called = written.path_link().after(call_view, call_steps);
            let head =
                written
                    .path_link()
                    .after_loop_head(loop_view, loop_steps, &Default::default());
            for (path, memory) in [(called, &call_memory), (head, &loop_memory)] {
                assert_eq!(
                    ProgramPoint::of_state(memory, &path)
                        .indexed_integer_version(&slot, LoadKind::Int32)
                        .and_then(|point| point.read_version_id()),
                    original
                );
            }
        });
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|&(_, work)| work == samples[0].1),
        "{samples:?}"
    );
}

#[test]
fn complete_parameter_pointer_reads_keep_their_write_point_across_sibling_stores() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(38_154)),
    );
    let target = Address::symbolic(Variable(38_155));
    let stored = Pointer::new(target.clone(), ProgramType::Int32.ptr())
        .with_bounds(Some(SubobjectBounds::constant(target, 4)));
    let state = ExecutionState::new();
    let written = state.clone().with_memory(
        state
            .memory()
            .clone()
            .store(cell.clone(), ProgramValue::Pointer(stored.clone())),
    );
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let mut state = written.clone();
        for bits in 0..count {
            state = state.clone().with_memory(state.memory().clone().store(
                cell.offset_by_bytes(8),
                crate::kernel::test_terms::int32_literal_value(bits),
            ));
        }
        let (version, work) = crate::instrumentation::measure_deterministic_work(|| {
            state
                .program_point()
                .indexed_typed_version(&cell, stored.program_type())
                .expect("complete pointer store at the parameter cell")
        });
        assert_eq!(version.read_version_id(), written.program_point_id());
        let read = Pointer::from_point_read(version, stored.program_type(), &cell);
        assert_eq!(
            crate::kernel::eval::pointer_read_over_write_program_value(read.address()).as_ref(),
            Some(&stored)
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );

    let partial = written.clone().with_memory(written.memory().clone().store(
        cell.offset_by_bytes(4),
        crate::kernel::test_terms::int32_literal_value(0),
    ));
    assert!(
        partial
            .program_point()
            .indexed_typed_version(&cell, stored.program_type())
            .is_none()
    );
}

#[test]
fn boolean_and_complete_pointer_reads_keep_their_stores_across_sibling_writes() {
    let _session = crate::kernel::VerificationSession::enter();
    let flag = slot();
    let object = flag.offset_by_bytes(8);
    let callback = flag.offset_by_bytes(16);
    let sibling = flag.offset_by_bytes(24);
    let target = Address::symbolic(Variable(38_143));
    let pointer = Pointer::new(target.clone(), ProgramType::Int32.ptr())
        .with_bounds(Some(SubobjectBounds::constant(target, 4)));
    let function = Pointer::new(
        Address::function("callback_target"),
        ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr(),
    );
    let start =
        ExecutionState::new().with_memory(SymbolicMemory::new().with_block(flag.base.clone(), 28));
    let written = start.clone().with_memory(
        start
            .memory()
            .clone()
            .store(flag.clone(), ProgramValue::bool_constant(true))
            .store(object.clone(), ProgramValue::Pointer(pointer.clone()))
            .store(callback.clone(), ProgramValue::Pointer(function.clone())),
    );
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let mut state = written.clone();
        for value in 0..count {
            state = state.clone().with_memory(state.memory().clone().store(
                sibling.clone(),
                crate::kernel::test_terms::int32_literal_value(value),
            ));
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let point = state.program_point();
            let flag_version = point
                .indexed_typed_version(&flag, ProgramType::Bool)
                .unwrap();
            assert_eq!(flag_version.read_version_id(), written.program_point_id());
            assert!(
                point
                    .indexed_integer_version(&flag, LoadKind::UInt8)
                    .is_none()
            );
            for (cell, stored) in [(&object, &pointer), (&callback, &function)] {
                let version = point
                    .indexed_typed_version(cell, stored.program_type())
                    .unwrap();
                let read = Pointer::from_point_read(version, stored.program_type(), cell);
                assert_eq!(
                    read.address()
                        .as_loaded_value()
                        .unwrap()
                        .point
                        .read_version_id(),
                    written.program_point_id()
                );
                assert_eq!(
                    crate::kernel::eval::pointer_read_over_write_program_value(read.address())
                        .as_ref(),
                    Some(stored)
                );
            }
        });
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|&(_, work)| work <= samples[0].1 + 8),
        "{samples:?}"
    );
    let partial = written.clone().with_memory(written.memory().clone().store(
        object.offset_by_bytes(4),
        crate::kernel::test_terms::machine_value(
            crate::kernel::MachineIntegerType::UInt8,
            crate::kernel::test_terms::machine_literal(crate::kernel::MachineIntegerType::UInt8, 0),
        ),
    ));
    assert!(
        partial
            .program_point()
            .indexed_typed_version(&object, ProgramType::Int32.ptr())
            .is_none()
    );
}

#[test]
fn a_place_read_names_the_read_its_cell_holds_across_sibling_writes() {
    // `place_read_version` answers from the cell's own stored read, then the
    // point indexes: neither walks the sibling writes after it.
    let _session = crate::kernel::VerificationSession::enter();
    let cell = slot();
    let sibling = cell.offset_by_bytes(8);
    let start =
        ExecutionState::new().with_memory(SymbolicMemory::new().with_block(cell.base.clone(), 16));
    let earlier = start.program_point();
    let own_read = Pointer::from_point_read(
        earlier.pointer_read_point(&cell),
        ProgramType::Int32.ptr(),
        &cell,
    );
    let held = start.clone().with_memory(
        start
            .memory()
            .clone()
            .store(cell.clone(), ProgramValue::Pointer(own_read.clone())),
    );
    let expected = own_read.address().as_loaded_value().unwrap().point;
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let mut state = held.clone();
        for value in 0..count {
            state = state.clone().with_memory(state.memory().clone().store(
                sibling.clone(),
                crate::kernel::test_terms::int32_literal_value(value),
            ));
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let version = state
                .program_point()
                .place_read_version(&cell, ProgramType::Int32.ptr())
                .unwrap();
            assert_eq!(version.read_key(), expected.read_key());
        });
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|&(_, work)| work <= samples[0].1 + 8),
        "{samples:?}"
    );
}

#[test]
fn opaque_integer_call_outputs_follow_checked_local_effects() {
    for ty in [
        ProgramType::Int32,
        ProgramType::UInt32,
        ProgramType::Int8,
        ProgramType::UInt8,
        ProgramType::Int16,
        ProgramType::UInt16,
        ProgramType::Int64,
        ProgramType::UInt64,
        ProgramType::Int128,
        ProgramType::UInt128,
    ] {
        assert_opaque_integer_call_output(ty);
    }
}

fn assert_opaque_integer_call_output(ty: ProgramType) {
    let _session = crate::kernel::VerificationSession::enter();
    let output = slot();
    let sibling = SymbolicMemory::local_pointer("disjoint");
    let width = ty.byte_width();
    let output_range = crate::kernel::test_terms::int32_width_range(output.clone(), 0, 1, width);
    let sibling_range = crate::kernel::test_terms::int32_literal_range(sibling.clone(), 0, 1);
    let entry = ExecutionState::new().begin_function_entry_memory();
    let start = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .with_declared_scalar_block(output.base.clone(), width, ty)
            .with_block(sibling.base.clone(), 4),
    );
    let call = |state: &ExecutionState, index, range: &MemoryRange| {
        state
            .clone()
            .with_memory(state.memory().clone().with_call_memory_havoc(
                Variable(index),
                std::slice::from_ref(range),
                &PureFactContext::new(),
                None,
            ))
    };
    let output_return = |mut state: ExecutionState| {
        state.set_memory_directly(
            state
                .memory()
                .clone()
                .with_initialized_call_output(&output, width),
        );
        state
    };
    let returned = output_return(call(&start, 38_201, &output_range));
    let select = |state: &ExecutionState| state.program_point().ordinary_typed_version(&output, ty);
    let version = select(&returned).unwrap_or_else(|| panic!("opaque {ty:?} output has a version"));
    assert_eq!(version.read_version_id(), returned.program_point_id());
    assert_eq!(
        returned
            .program_point()
            .indexed_array_version(&AddressBase::ExternalArgument)
            .and_then(|version| version.read_version_id()),
        entry.program_point_id(),
        "an initialized local call output preserves the caller array version"
    );
    assert!(version.indexed_integer_store_value().is_none());
    assert!(returned.memory().known_value(&output).is_none());
    // The output identifies one integer cell, even when another type uses
    // the same load-kind carrier.
    for unrelated_type in [
        ProgramType::Bool,
        ProgramType::Int32.ptr(),
        ProgramType::Float64,
    ] {
        assert!(
            returned
                .program_point()
                .ordinary_typed_version(&output, unrelated_type)
                .is_none(),
            "{ty:?} output cannot name a {unrelated_type:?} read"
        );
    }
    assert!(
        returned
            .memory()
            .has_initialized_bytes_under(&output, width, &PureFactContext::new())
    );

    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut state = returned.clone();
        for i in 0..size {
            state = call(&state, 39_000 + i, &sibling_range);
        }
        let (selected, work) =
            crate::instrumentation::measure_deterministic_work(|| select(&state));
        assert_eq!(selected, Some(version.clone()));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );

    let changed = call(&returned, 40_000, &output_range);
    assert!(select(&changed).is_none());
    let returned_again = output_return(changed);
    let new_version = select(&returned_again).expect("the new output has its own version");
    assert_eq!(
        new_version.read_version_id(),
        returned_again.program_point_id()
    );
    assert_ne!(new_version, version);
}

#[test]
fn fold_cell_instantiation_keeps_the_entry_point_across_disjoint_stores() {
    use crate::kernel::IntegerTerm;

    let _session = crate::kernel::VerificationSession::enter();
    let entry = ExecutionState::new().begin_function_entry_memory();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(4));
    let local = slot();
    let declared = entry
        .clone()
        .with_memory(entry.memory().clone().with_block(local.base.clone(), 4));
    let accumulator = Variable(38_231);
    let item = Variable(38_232);
    let symbolic_cell = cell.with_offset(crate::kernel::test_terms::int32_var_offset(item, 4));
    let read = |source: &ProgramPoint, address: &Address| {
        let point = source
            .entry_integer_version(address, LoadKind::Int32)
            .unwrap();
        int32_read(point, address.clone())
    };
    let observation = |term: &crate::kernel::KernelTerm| {
        IntegerTerm::from_machine(MachineIntegerType::Int32, view(term)).unwrap()
    };
    let expected = read(&entry.program_point(), &cell);
    let expected_integer = observation(&expected);
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let mut state = declared.clone();
        for value in 0..count {
            state = state.clone().with_memory(state.memory().clone().store(
                local.clone(),
                crate::kernel::test_terms::int32_literal_value(value),
            ));
        }
        let body = read(&state.program_point(), &symbolic_cell);
        let integer_body = observation(&body);
        let ((native, integer), work) = crate::instrumentation::measure_deterministic_work(|| {
            let native = int32_fold(
                int32_literal(1),
                int32_literal(2),
                int32_literal(0),
                accumulator,
                item,
                body.clone(),
            );
            let integer = crate::kernel::reasoning::instantiate_integer_range_fold_step(
                &integer_body,
                accumulator,
                &IntegerTerm::constant_i64(0),
                item,
                &IntegerTerm::constant_i64(1),
                Some(MachineIntegerType::Int32),
            )
            .unwrap();
            (native, integer)
        });
        assert_eq!(native, expected);
        assert_eq!(integer, expected_integer);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 8),
        "{samples:?}"
    );
}

#[test]
fn generic_entry_cells_and_compact_runs_keep_the_same_version_across_local_stores() {
    let _session = crate::kernel::VerificationSession::enter();
    let parameter = crate::kernel::TypeParameterName::intern("PointNamedCell");
    let ty = ProgramType::Parameter(parameter);
    let base = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let cell = base.offset_by_bytes(ty.byte_width());
    let entry = ExecutionState::new().begin_function_entry_memory();
    let source = entry.program_point();
    let expected =
        crate::kernel::AlgebraicTermNode::parameter_cell_load(&source, cell.clone(), parameter);
    let ProgramValue::Parameter(expected_term) = &expected else {
        panic!("generic cell has its abstract type");
    };
    let crate::kernel::AlgebraicTermNode::MemoryLoad { point, .. } = &expected_term.node else {
        panic!("generic cell has its own read");
    };
    assert_eq!(point.read_version_id(), source.id());

    let local = slot();
    let declared = entry
        .clone()
        .with_memory(entry.memory().clone().with_block(local.base.clone(), 4));
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let mut state = declared.clone();
        for value in 0..count {
            state = state.clone().with_memory(state.memory().clone().store(
                local.clone(),
                crate::kernel::test_terms::int32_literal_value(value),
            ));
        }
        let source = state.program_point();
        let run = crate::kernel::CellRun::new_at(
            base.clone(),
            ty.byte_width(),
            ty,
            count,
            source.clone(),
            crate::kernel::RunValueMode::Load,
            crate::kernel::IndexIntervals::default(),
        );
        let ((named, compact), work) = crate::instrumentation::measure_deterministic_work(|| {
            let named = crate::kernel::AlgebraicTermNode::parameter_cell_load(
                &source,
                cell.clone(),
                parameter,
            );
            (named, run.value(1))
        });
        assert_eq!(named, expected);
        assert_eq!(compact, expected);
        samples.push(work);
    }
    assert_eq!(samples, vec![samples[0]; samples.len()]);

    let other_entry = ExecutionState::new().begin_function_entry_memory();
    assert_ne!(
        crate::kernel::AlgebraicTermNode::parameter_cell_load(
            &other_entry.program_point(),
            cell.clone(),
            parameter,
        ),
        expected,
    );
    let changed = entry
        .clone()
        .with_memory(entry.memory().clone().store(cell.clone(), expected.clone()));
    assert!(
        changed
            .program_point()
            .generic_entry_version(&cell, parameter)
            .is_none()
    );
}

#[test]
fn a_static_scalar_entry_version_ignores_disjoint_writes_in_its_block() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = SymbolicMemory::global_pointer("static_read");
    let entry = ExecutionState::new().begin_function_entry_memory();
    let entry = entry
        .clone()
        .with_function_entry_memory(entry.memory().clone().with_block(cell.base.clone(), 4100));
    let store = |state: &ExecutionState, address, bits| {
        state.clone().with_memory(state.memory().clone().store(
            address,
            crate::kernel::test_terms::int32_literal_value(bits),
        ))
    };
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let mut state = entry.clone();
        for index in 1..=count {
            state = store(&state, cell.offset_by_bytes(4 * index), index);
        }
        let point = state.program_point();
        let (version, work) = crate::instrumentation::measure_deterministic_work(|| {
            point.unwritten_static_scalar_version(&cell, ProgramType::Int32)
        });
        assert_eq!(
            version.and_then(|point| point.read_version_id()),
            entry.program_point_id(),
        );
        assert!(
            store(&state, cell.clone(), 0)
                .program_point()
                .unwritten_static_scalar_version(&cell, ProgramType::Int32)
                .is_none()
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn a_static_scalar_entry_version_ignores_disjoint_call_ranges_in_its_block() {
    use crate::kernel::{ExecutionBudget, ExpressionOutcome, ProgramExpression};

    let _session = crate::kernel::VerificationSession::enter();
    let cell = SymbolicMemory::global_pointer("static_call_read");
    let entry = ExecutionState::new().begin_function_entry_memory();
    let entry = entry
        .clone()
        .with_function_entry_memory(entry.memory().clone().with_block(cell.base.clone(), 8));
    let facts = PureFactContext::new();
    let range = |address| crate::kernel::test_terms::int32_literal_range(address, 0, 1);
    let sibling = range(cell.offset_by_bytes(4));
    let overlap = range(cell.clone());
    let call = |state: &ExecutionState, id, writes: &MemoryRange| {
        state
            .clone()
            .with_memory(state.memory().clone().with_storage_memory_havoc(
                Variable(id),
                std::slice::from_ref(writes),
                &facts,
            ))
    };
    let selected = |state: &ExecutionState| {
        state
            .program_point()
            .unwritten_static_scalar_version(&cell, ProgramType::Int32)
    };
    let read = ProgramExpression::Load(Box::new(ProgramExpression::value(
        ProgramValue::typed_pointer(cell.clone(), ProgramType::Int32.ptr()),
    )));
    let mut samples = Vec::new();
    for count in [4, 64, 256] {
        let mut state = entry.clone();
        for index in 0..count {
            state = call(&state, 91_000 + index, &sibling);
        }
        let (version, work) =
            crate::instrumentation::measure_deterministic_work(|| selected(&state));
        assert_eq!(
            version.and_then(|point| point.read_version_id()),
            entry.program_point_id()
        );
        let changed = call(&state, 92_000, &overlap);
        assert!(selected(&changed).is_none());
        assert!(selected(&call(&changed, 92_001, &sibling)).is_none());
        samples.push(work);

        let state = state.with_resource_context(ResourceContext::new().unchecked_with_fact(
            ResourceFact::view_memory(MemoryRange::access(cell.clone(), ProgramType::Int32)),
        ));
        let paths = crate::kernel::eval::evaluate_expression_value_paths(
            &state,
            &read,
            &facts,
            &mut ExecutionBudget::new(),
        )
        .expect("checked C read");
        let [path] = paths.as_slice() else {
            panic!("expected one read path");
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            panic!("expected a symbolic int32 value");
        };
        let value = value.native();
        let ProgramValue::Int32(word) = value.as_ref() else {
            panic!("expected a typed int32 load");
        };
        let (point, address, kind) = word
            .operand_view()
            .written_read_parts()
            .expect("typed int32 load");
        assert_eq!(kind, LoadKind::Int32);
        assert_eq!(*address, cell);
        assert_eq!(point.read_version_id(), entry.program_point_id());
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

/// A caller cell no write reached keeps its entry version across writes to
/// other cells of the same parameter origin. Selecting it costs a lookup
/// per byte of the read, not a walk over the writes before it.
#[test]
fn an_unwritten_parameter_cell_keeps_its_entry_version_across_sibling_writes() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let entry = ExecutionState::new().begin_function_entry_memory();
    let store = |state: &ExecutionState, address: Address, bits| {
        state.clone().with_memory(state.memory().clone().store(
            address,
            crate::kernel::test_terms::int32_literal_value(bits),
        ))
    };
    let read = |state: &ExecutionState, address: &Address| {
        state
            .program_point()
            .entry_integer_version(address, LoadKind::Int32)
    };
    let at_entry = read(&store(&entry, cell.offset_by_bytes(4), 0), &cell)
        .expect("an entry version after one sibling write");
    assert_eq!(at_entry.read_version_id(), entry.program_point_id());
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let mut state = entry.clone();
        for index in 1..=count {
            state = store(&state, cell.offset_by_bytes(4 * index), index);
        }
        let point = state.program_point();
        let (version, work) = crate::instrumentation::measure_deterministic_work(|| {
            point.entry_integer_version(&cell, LoadKind::Int32)
        });
        // The same read term as one taken before the other writes.
        assert_eq!(version.as_ref(), Some(&at_entry), "at {count} writes");
        samples.push(work);

        // A write reaching any byte of the cell ends its entry version.
        assert!(read(&store(&state, cell.offset_by_bytes(2), 0), &cell).is_none());
        assert!(read(&store(&state, cell.clone(), 0), &cell).is_none());
        // A write from another parameter origin may alias the cell.
        let other_origin = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(38_901)),
        );
        assert!(read(&store(&state, other_origin, 0), &cell).is_none());
        // A write through a pointer of unknown storage may too.
        assert!(
            read(
                &store(&state, Address::symbolic(Variable(38_902)), 0),
                &cell
            )
            .is_none()
        );
        // A local store leaves caller storage alone.
        let local = SymbolicMemory::local_pointer("unwritten_parameter_local");
        let with_local = state
            .clone()
            .with_memory(state.memory().clone().with_block(local.base.clone(), 4));
        assert_eq!(
            read(&store(&with_local, local, 0), &cell).as_ref(),
            Some(&at_entry)
        );
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

/// An observation names a cell the state already holds and changes no
/// byte, so it reaches no new point: a state that observes many cells
/// still stands at the node of its last write, and one more observation
/// costs the same however many came before.
#[test]
fn observations_fold_into_the_point_they_observe() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = |index: u32| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::constant(8 * i64::from(index)),
        )
    };
    let state = ExecutionState::new();
    let written = state.clone().with_memory(
        state
            .memory()
            .clone()
            .store(cell(0), crate::kernel::test_terms::int32_literal_value(7)),
    );
    let point = written.program_point_id().expect("a store reaches a point");
    let mut samples = Vec::new();
    for count in [16_u32, 64, 256] {
        let mut state = written.clone();
        for index in 1..count {
            let memory = state.memory().clone().materialize_named_cell(
                cell(index),
                crate::kernel::test_terms::int32_literal_value(index),
            );
            state = state.with_memory(memory);
        }
        assert_eq!(state.program_point_id(), Some(point));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let memory = state.memory().clone().materialize_named_cell(
                cell(count),
                crate::kernel::test_terms::int32_literal_value(count),
            );
            state = state.clone().with_memory(memory);
        });
        assert_eq!(state.program_point_id(), Some(point));
        assert!(state.memory().cells.contains_key(&cell(count)));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

/// A read's interned key, and a point's `Eq`, `Ord` and `Hash`, come from the
/// point alone (step 4f): comparing two equal reads, or two points, reads no
/// node, so the cost is the same however many points the session built.
#[test]
fn interned_reads_compare_without_reading_the_node_table() {
    use std::hash::{Hash, Hasher};
    let hash = |point: &ProgramPoint| {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        point.hash(&mut hasher);
        hasher.finish()
    };
    let mut samples = Vec::new();
    for count in [16_u32, 256, 4096] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut state =
            ExecutionState::new().with_memory(SymbolicMemory::new().with_block("local:slot", 4));
        for value in 0..count {
            state = super::stored(&state, value);
        }
        assert!(super::super::session_nodes::len() >= count as usize);
        let point = state.program_point();
        let read_point = point.clone().for_exact_read();
        let address = super::slot();
        let read = || int32_read(read_point.clone(), address.clone());
        let interned = read();
        let (work, lookups) = super::super::session_nodes::lookups_in(|| {
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(read(), interned);
            });
            work
        });
        let ((), compare_lookups) = super::super::session_nodes::lookups_in(|| {
            for (left, right) in [(&point, &point.clone()), (&read_point, &read_point.clone())] {
                assert_eq!(left, right);
                assert_eq!(left.cmp(right), std::cmp::Ordering::Equal);
                assert_eq!(hash(left), hash(right));
            }
        });
        assert_eq!(compare_lookups, 0, "Eq, Ord or Hash read the node table");
        samples.push((work, lookups));
    }
    assert!(
        samples.iter().all(|&sample| sample == samples[0]),
        "{samples:?}"
    );
}

/// A lifetime end retires one object and writes no byte of any other. A
/// parameter cell written before reference carriers go out of scope keeps
/// that write's version, at the same cost however many end in between.
#[test]
fn a_parameter_cell_keeps_its_write_version_across_reference_lifetime_ends() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let entry = ExecutionState::new().begin_function_entry_memory();
    let written = entry.clone().with_memory(entry.memory().clone().store(
        cell.clone(),
        crate::kernel::test_terms::int32_literal_value(19),
    ));
    let version = |state: &ExecutionState| {
        state
            .program_point()
            .unchanged_since(&cell, 4)
            .and_then(|version| version.id())
    };
    let at_write = version(&written).expect("a version after the write");
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let mut state = written.clone();
        for index in 0..count {
            let carrier = AddressBase::ReferenceCarrier {
                referent: std::sync::Arc::new(format!("lifetime_carrier_{index}").into()),
                instance: crate::kernel::LocalStorageInstance::Implicit,
            };
            let declared = state.memory().clone().with_block(carrier.clone(), 8);
            state = state
                .clone()
                .with_memory(declared.without_local_block(&carrier));
        }
        let point = state.program_point();
        let (read, work) = crate::instrumentation::measure_deterministic_work(|| {
            point
                .unchanged_since(&cell, 4)
                .and_then(|version| version.id())
        });
        assert_eq!(read, Some(at_write), "after {count} lifetime ends");
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn a_block_a_call_creates_is_read_no_earlier_than_that_call() {
    let _session = crate::kernel::VerificationSession::enter();
    let held = Address::new(AddressBase::Heap(38_160), AddressOffset::constant(0));
    let start = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(held.base.clone(), 8))
        .begin_function_entry_memory();
    let version = |state: &ExecutionState, address: &Address| {
        state
            .program_point()
            .unchanged_since(address, 4)
            .and_then(|version| version.id())
    };
    let creating_call = |state: &ExecutionState, block: &AddressBase| {
        let mut state = state.clone();
        state.complete_staged_memory_as_call_effect(Some(block), &[]);
        state
    };
    let entry = version(&start, &held).expect("a version at entry");
    for block in [AddressBase::Heap(38_161), AddressBase::Temporary(38_162)] {
        let created = Address::new(block.clone(), AddressOffset::constant(0));
        let called = creating_call(&start, &block);
        let effect = called.program_point_id();
        assert_ne!(effect, Some(entry));
        let mut samples = Vec::new();
        for count in [4, 64, 1024] {
            let (state, building) = crate::instrumentation::measure_deterministic_work(|| {
                (0..count).fold(called.clone(), |state, index| {
                    creating_call(&state, &AddressBase::Heap(39_000 + index))
                })
            });
            let ((), reading) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(version(&state, &created), effect, "after {count} calls");
                assert_eq!(version(&state, &held), Some(entry), "after {count} calls");
            });
            samples.push((building, reading));
        }
        assert!(
            samples.iter().all(|&(_, reading)| reading == samples[0].1),
            "{samples:?}"
        );
        // Each call adds one entry to an indexed map.
        assert!(samples[2].0 <= 256 * 4 * samples[0].0, "{samples:?}");
    }
}

#[test]
fn a_returned_temporary_renames_a_pointer_read_only_once_a_callee_receives_it() {
    let _session = crate::kernel::VerificationSession::enter();
    // A pointer a call returned: nothing says what it points to.
    let unplaced = Address::symbolic(Variable(38_170));
    let start = ExecutionState::new()
        .with_memory(SymbolicMemory::new())
        .begin_function_entry_memory();
    let version = |state: &ExecutionState| {
        state
            .program_point()
            .unchanged_since(&unplaced, 4)
            .and_then(|version| version.id())
    };
    let call =
        |state: &ExecutionState, created: Option<&AddressBase>, received: &[&AddressBase]| {
            let mut state = state.clone();
            state.complete_staged_memory_as_call_effect(created, received);
            state
        };
    let entry = version(&start).expect("a version at entry");
    let temporary = AddressBase::Temporary(38_172);
    let created = call(&start, Some(&temporary), &[]);
    assert_eq!(version(&created), Some(entry));
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let returned = (0..count).fold(created.clone(), |state, index| {
            call(&state, Some(&AddressBase::Temporary(39_000 + index)), &[])
        });
        assert_eq!(version(&returned), Some(entry), "after {count} calls");
        let (received, work) = crate::instrumentation::measure_deterministic_work(|| {
            let received = call(&returned, None, &[&temporary]);
            // The read is named where the temporary's own bytes are.
            assert_eq!(version(&received), created.program_point_id());
            received
        });
        // A later temporary the callee did not receive changes nothing.
        let later = call(&received, Some(&AddressBase::Temporary(38_173)), &[]);
        assert_eq!(version(&later), created.program_point_id());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
    // A heap block may reuse an address an earlier pointer holds.
    let allocated = call(&start, Some(&AddressBase::Heap(38_171)), &[]);
    assert_eq!(version(&allocated), allocated.program_point_id());
}

/// A call that may write memory no clause names asks only about the cells the
/// caller does not hold, however many it does, once the first such call has
/// placed them. One whose range the caller gave up since is asked about again.
/// Nor does it visit the locals whose address is never taken.
#[test]
fn a_call_writing_unnamed_memory_does_not_visit_the_cells_the_caller_holds() {
    use crate::kernel::primitives::{CallKeptOwnership, CallKeptRanges};
    use crate::kernel::test_terms::{int32_literal_range, int32_literal_value};

    use crate::kernel::{
        CompositeResourceDefinition, MemorySegment, ProgramType, ResourceSpec, program_expression,
        test_terms::int32_pointer,
    };

    let boxed = CompositeResourceDefinition::new(
        "boxed",
        vec![crate::kernel::program_parameter(
            "p",
            ProgramType::Int32.ptr(),
        )],
        None,
        false,
        vec![ResourceSpec::owned_memory(MemorySegment::new(
            program_expression::variable("p"),
            program_expression::int32_literal(0),
            program_expression::int32_literal(1),
        ))],
        vec![],
    );
    let shapes: [(&str, fn(Address) -> ResourceFact); 3] = [
        ("owned", |cell| {
            ResourceFact::own_memory(int32_literal_range(cell, 0, 1))
        }),
        ("viewed", |cell| {
            ResourceFact::view_memory(int32_literal_range(cell, 0, 1))
        }),
        ("folded", |cell| {
            ResourceFact::own_composite("boxed".into(), vec![int32_pointer(cell)])
        }),
    ];
    let mut samples = Vec::new();
    for ((shape, fact), count) in shapes
        .into_iter()
        .flat_map(|shape| [4u64, 16, 64, 256].map(|count| (shape, count)))
    {
        let _session = crate::kernel::VerificationSession::enter();
        let registries = crate::kernel::primitives::capture_block_registries();
        let private = |index: u64| format!("private_{index}");
        crate::kernel::primitives::set_never_address_taken_locals(
            (0..count).map(|index| private(index).into()).collect(),
        );
        let context = PureFactContext::new();
        let block = |index: u64| {
            Address::new(
                AddressBase::Heap(980_000 + index),
                AddressOffset::constant(0),
            )
        };
        let value = || int32_literal_value(7);
        // The last block is never the caller's.
        let mut memory = SymbolicMemory::new();
        for index in 0..=count {
            memory = memory
                .with_block(block(index).base.clone(), 8)
                .store(block(index), value());
        }
        for index in 0..count {
            let slot = SymbolicMemory::local_pointer(private(index));
            memory = memory.with_block(slot.base.clone(), 4).store(slot, value());
        }
        let owned = |held: std::ops::Range<u64>| {
            ResourceContext::new().unchecked_with_facts(held.map(|index| fact(block(index))))
        };
        let call = |memory: SymbolicMemory, variable, held| {
            let kept = CallKeptOwnership::new(
                held,
                CallKeptRanges::new(ResourceContext::new(), vec![], Some([boxed.clone()].into())),
                &context,
            )
            .keeping_cells();
            let before = memory.clone();
            let ranges = [MemoryRange::unnamed_footprint()];
            let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
                memory.with_call_memory_havoc(Variable(variable), &ranges, &context, Some(&kept))
            });
            assert!(after.matches_call_memory_havoc_result(
                &before,
                &ranges,
                &context,
                Some(&kept)
            ));
            (after, work)
        };
        let all = owned(0..count);
        let (first, _) = call(memory, 981_000, all.clone());
        assert_eq!(first.known_value(&block(count)), None);
        let again = first.store(block(count), value());
        let (second, repeated) = call(again, 981_001, all.clone());
        // Give up one range, keeping the rest of the context. A view is not
        // consumed: it goes with the borrow that lent it.
        let consumed = shape != "viewed";
        let fewer = if consumed {
            all.without_fact(&fact(block(0)), &context)
                .expect("the held range")
        } else {
            owned(1..count)
        };
        let (third, given_up) = call(second.clone(), 981_002, fewer);
        for index in 1..count {
            assert_eq!(third.known_value(&block(index)), Some(value()));
        }
        assert_eq!(second.known_value(&block(0)), Some(value()));
        assert_eq!(second.known_value(&block(count)), None);
        assert_eq!(third.known_value(&block(0)), None);
        for index in 0..count {
            let slot = SymbolicMemory::local_pointer(private(index));
            assert_eq!(third.known_value(&slot), Some(value()));
        }
        samples.push((shape, repeated, consumed.then_some(given_up)));
        crate::kernel::primitives::restore_block_registries(&registries);
    }
    assert!(
        samples
            .chunk_by(|a, b| a.0 == b.0)
            .all(|sizes| { sizes.iter().all(|sample| *sample == sizes[0]) }),
        "{samples:?}"
    );
}

/// The exit of a call that ends blocks its named ranges cover costs the same
/// for each range and block, and leaves a read of a cell the call wrote named
/// at the call's effect.
#[test]
fn a_call_exit_looks_up_each_block_it_ends_once() {
    use crate::kernel::test_terms::{int32_allocation_size, int32_literal_range};

    let mut samples = Vec::new();
    for count in [8u64, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let context = PureFactContext::new();
        let cell = slot();
        let size = || int32_allocation_size(int32_literal(4));
        let freed = |index: u64| {
            Address::new(
                AddressBase::Heap(990_000 + index),
                AddressOffset::constant(0),
            )
        };
        let mut memory = SymbolicMemory::new().with_block(cell.base.clone(), 8);
        for index in 0..count {
            memory = memory
                .with_heap_allocation_claim(freed(index), size())
                .unwrap();
        }
        let before = stored(&ExecutionState::new().with_memory(memory), 7);
        let ranges = std::iter::once(cell.clone())
            .chain((0..count).map(freed))
            .map(|base| int32_literal_range(base, 0, 1))
            .collect::<Vec<_>>();
        let mut memory = before.memory().clone().with_call_memory_havoc(
            Variable(990_900),
            &ranges,
            &context,
            None,
        );
        let steps = memory.pending_steps.take();
        let effect = before.program_point().path_link().after_call_effect(
            intern_memory_ref(&memory),
            steps,
            None,
            &[],
        );
        for index in 0..count {
            memory = if index % 2 == 0 {
                memory.free_heap_block(&freed(index), &context).unwrap()
            } else {
                memory.retire_contract_heap_allocation_claim(&freed(index), &size(), &context)
            };
        }
        let steps = memory.pending_steps.take();
        let shared = intern_memory_ref(&memory);
        let (exit, work) = crate::instrumentation::measure_deterministic_work(|| {
            effect.at_new_point(shared, steps)
        });
        let touched = |link: &PathLink| {
            let node = link.node().unwrap();
            node.touch_index.last_change(&cell, 4).node().unwrap().id
        };
        assert_eq!(touched(&exit), touched(&effect));
        samples.push((count as usize, work));
    }
    assert!(
        samples
            .windows(2)
            .all(|pair| pair[1].1 <= 5 * pair[0].1.max(1)),
        "ending blocks at a call's exit grows faster than their number: {samples:?}"
    );
}

/// A read of memory the caller kept finds its version before the call in
/// constant work, however many blocks that call freed: both when the frees
/// are recorded with the call's effect and when they are a later point.
#[test]
fn a_kept_read_after_a_call_does_not_walk_the_blocks_it_freed() {
    use crate::kernel::primitives::{CallKeptOwnership, CallKeptRanges};
    use crate::kernel::test_terms::{int32_allocation_size, int32_literal_range};

    let mut samples = Vec::new();
    for count in [4u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let context = PureFactContext::new();
        let cell = slot();
        let lost = cell.offset_by_bytes(4);
        let size = || int32_allocation_size(int32_literal(4));
        let freed = |index| {
            Address::new(
                AddressBase::Heap(960_000 + index),
                AddressOffset::constant(0),
            )
        };
        let mut memory = SymbolicMemory::new().with_block(cell.base.clone(), 8);
        for index in 0..count {
            memory = memory
                .with_heap_allocation_claim(freed(index), size())
                .unwrap();
        }
        let before = stored(&ExecutionState::new().with_memory(memory), 7);
        let kept = CallKeptOwnership::new(
            ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
                int32_literal_range(cell.clone(), 0, 1),
            )),
            CallKeptRanges::new(ResourceContext::new(), vec![], None),
            &context,
        );
        let called = before
            .memory()
            .clone()
            .with_call_memory_havoc(
                Variable(960_900),
                &[MemoryRange::unnamed_footprint()],
                &context,
                Some(&kept),
            )
            .with_block(AddressBase::Heap(970_000), 4);
        let free_all = |mut memory: SymbolicMemory| {
            for index in 0..count {
                memory =
                    memory.retire_contract_heap_allocation_claim(&freed(index), &size(), &context);
            }
            memory
        };
        let effect = |mut memory: SymbolicMemory| {
            let steps = memory.pending_steps.take();
            let shared = intern_memory_ref(&memory);
            (
                before
                    .program_point()
                    .path_link()
                    .after_call_effect(shared, steps, None, &[]),
                memory,
            )
        };
        let (together, _) = effect(free_all(called.clone()));
        let (called, memory) = effect(called);
        let mut memory = free_all(memory);
        let steps = memory.pending_steps.take();
        let later = called.at_new_point(intern_memory_ref(&memory), steps);
        for (shape, link) in [together, later].into_iter().enumerate() {
            let after = link.memory().unwrap().clone();
            let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                link.recorded_call_havoc_past_claims(&after, &cell)
            });
            let found = found.expect("the call that kept the cell");
            assert_eq!(found.start.memory(), before.memory());
            let MemoryDerivation::CallHavoc {
                kept_by_caller: Some(kept),
                ..
            } = &*found.step
            else {
                panic!("a call that kept memory");
            };
            assert!(kept.range_holding(&context, None, &cell, 4).is_some());
            assert!(kept.range_holding(&context, None, &lost, 4).is_none());
            samples.push((shape, count, work));
        }
    }
    assert!(
        samples
            .iter()
            .all(|&(shape, _, work)| work == samples[shape].2),
        "{samples:?}"
    );
}
