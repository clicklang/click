// Scaling tests of `src/kernel/primitives/memory_state.rs` (module `initialization_record_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn indexed_integer_reads_keep_symbolic_payloads_cold() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = SymbolicMemory::local_pointer("indexed_count");
    let format = MachineIntegerType::UInt64;
    let mut samples = Vec::new();
    for arity in [4, 16, 64] {
        let application = SharedPureApplication::intern(
            "indexed_count".into(),
            (0..arity)
                .map(|index| {
                    PureFunctionArgument::from(crate::kernel::test_terms::int32_literal_value(
                        index,
                    ))
                })
                .collect(),
        );
        let observation = SharedMachineIntegerTerm::from_shared(
            format,
            KernelTerm::application_count(&application),
        )
        .unwrap();
        let selected = KernelTerm::machine_observation_leaf(format, observation.clone());
        let mut memory = SymbolicMemory::new();
        Arc::make_mut(&mut memory.cells)
            .insert_retained(pointer.clone(), ExecutionValue::Shared(selected).into());
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(memory.indexed_read_is_defined(&pointer, ProgramType::UInt64));
            assert!(memory.indexed_read_is_defined(&pointer, ProgramType::Int64));
            assert!(!memory.indexed_read_is_defined(&pointer, ProgramType::Int32));
            assert_eq!(
                memory.indexed_integer_constant(&pointer, format, false),
                None
            );
            assert_eq!(
                memory.indexed_integer_constant(&pointer, format, true),
                None
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!observation.has_boxed_operand());
        assert!(!application.has_native_call_output());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}

#[test]
fn unwritten_output_preserves_external_runs_without_expanding_their_slots() {
    let mut samples = Vec::new();
    for count in [8u32, 32, 128, 512, 65536] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(924_050));
        let output = Address::symbolic(Variable(924_051));
        let before = SymbolicMemory::new()
            .with_seeded_cells(
                field.clone(),
                1,
                ProgramType::UInt8,
                0,
                count,
                intern_memory(SymbolicMemory::new()),
            )
            .with_uninitialized_object(output.clone(), 4);
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            before.without_possible_aliasing_cells(&output, 1, &PureFactContext::new())
        });
        assert!(after.has_initialized_bytes_at(&field, count));
        assert!(!after.has_initialized_bytes_at(&field, count + 1));
        assert_eq!(after.heap.initialized.len(), 1);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn a_declared_object_makes_dropping_its_runs_one_query() {
    // With the declaration's object recorded, a havoc dropping its runs
    // costs the runs, not their slots, whatever the struct count.
    let mut works = Vec::new();
    for count in [1_000u32, 10_000, 100_000] {
        // One name length: admitting a block charges its name's bytes.
        let block = format!("local:record-declared-{count:06}");
        let memory =
            zero_runs(&block, count, 8).with_initialized_object(&element(&block, 0), count * 8);
        let (havoc, work) =
            crate::instrumentation::measure_deterministic_work(|| loop_havoc(memory, 924_006));
        assert!(havoc.has_initialized_bytes_at(&element(&block, 0), count * 8));
        works.push(work);
    }
    assert!(
        works.windows(2).all(|pair| pair[0] == pair[1]),
        "dropping declared runs cost {works:?} work units"
    );
}

#[test]
fn a_covering_query_scales_with_the_cells_it_crosses() {
    // A read bounded to two elements of an array whose every element is
    // a cached cell costs those two cells, whatever the array's size.
    let mut works = Vec::new();
    for count in [64i64, 512, 4096] {
        // Measure each size cold, not against observations a smaller size
        // interned earlier in the same session.
        let _session = crate::kernel::VerificationSession::enter();
        // One name length: admitting a block charges its name's bytes.
        let block = format!("local:record-cells-{count:06}");
        let mut memory =
            SymbolicMemory::new().with_block(block.as_str(), u32::try_from(4 * count).unwrap());
        for index in 0..count {
            memory = memory.store(
                element(&block, index),
                crate::kernel::test_terms::int32_literal_value(1),
            );
        }
        let index = crate::kernel::test_terms::int32_var(Variable(924_008));
        let read = Address::new(
            AddressBase::from(block.as_str()),
            crate::kernel::test_terms::scale_int32(index.clone(), 4),
        );
        let assumptions = index_between(&index, 7, 8);
        let (covered, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.has_initialized_bytes_under(&read, 4, &assumptions)
        });
        assert!(covered);
        works.push(work);
    }
    assert!(
        works.windows(2).all(|pair| pair[0] == pair[1]),
        "covering queries cost {works:?} work units"
    );
}

#[test]
fn forgotten_external_initialization_does_not_scan_unrelated_cached_cells() {
    let mut samples = Vec::new();
    for count in [16u32, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(924_052));
        let output = Address::new(AddressBase::Heap(924_053), AddressOffset::constant(0));
        let background = |index| {
            Address::new(
                AddressBase::Heap(925_000 + u64::from(index)),
                AddressOffset::constant(0),
            )
        };
        let mut before =
            SymbolicMemory::new().store(field.clone(), ProgramValue::pointer(Address::null()));
        for index in 0..count {
            before = before.store(
                background(index),
                crate::kernel::test_terms::int32_literal_value(7),
            );
        }
        let before = before.with_uninitialized_object(output.clone(), 4);
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            before.without_possible_aliasing_cells(&output, 1, &PureFactContext::new())
        });
        assert!(after.known_value(&field).is_none());
        assert!(after.has_initialized_bytes_at(&field, 8));
        assert!(after.known_value(&background(count - 1)).is_some());
        assert!(!after.has_initialized_bytes_at(&output, 1));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

/// Whether a value of unknown size is written, and storing one, read the
/// unwritten objects of its own block and no others.
#[test]
fn a_value_of_unknown_size_reads_only_its_own_unwritten_objects() {
    let mut samples = Vec::new();
    for count in [4_u32, 32, 256] {
        let (start, memory, value) = unknown_size_value("whole");
        let mut memory = memory.store(start.clone(), value.clone());
        for index in 0..count {
            let other = SymbolicMemory::local_pointer(&format!("other{index}"));
            memory = memory.with_uninitialized_object(other, 8);
        }
        let partial = memory
            .clone()
            .with_uninitialized_object(start.offset_by_bytes(8), 8);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(memory.holds_whole_value(&start));
            assert!(!partial.holds_whole_value(&start));
            assert!(
                partial
                    .store(start.clone(), value)
                    .holds_whole_value(&start)
            );
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}

/// A call that hands a value of unknown size back written reads the unwritten
/// objects of that value's block and no others.
#[test]
fn a_value_handed_back_whole_reads_only_its_own_unwritten_objects() {
    let samples = [4_u32, 32, 256].map(|count| {
        let (start, mut memory, value) = unknown_size_value("whole");
        let extent = crate::kernel::AccessExtent::of_type(value.program_type());
        let whole = MemoryRange::of_access(&start, extent);
        for index in 0..count {
            let other = SymbolicMemory::local_pointer(&format!("other{index}"));
            memory = memory.with_uninitialized_object(other, 8);
        }
        let taken = memory
            .with_uninitialized_object(start.clone(), SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN);
        assert!(!taken.holds_whole_value(&start));
        let (filled, work) = crate::instrumentation::measure_deterministic_work(|| {
            taken.with_whole_value_written(&start, &whole)
        });
        assert!(filled.holds_whole_value(&start));
        assert!(filled.may_read_uninitialized_object(&SymbolicMemory::local_pointer("other0"), 1));
        work
    });
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}
