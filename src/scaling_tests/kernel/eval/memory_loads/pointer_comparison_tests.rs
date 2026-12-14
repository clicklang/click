use super::*;

#[test]
fn exact_pointer_read_reuses_the_indexed_store_across_local_history() {
    let work = [4u32, 16, 64, 256].map(|count| {
        let _session = VerificationSession::enter();
        let slot = Address::new(
            "local:pointer-holding-slot".into(),
            AddressOffset::constant(0),
        );
        let unrelated = Address::new("local:unrelated-scalar".into(), AddressOffset::constant(0));
        let value_type = ProgramType::Int32Pointer;
        let target = Pointer::new(Address::symbolic(Variable(989_013)), value_type);
        let mut state = ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block(slot.base.clone(), value_type.byte_width())
                .with_block(unrelated.base.clone(), 4)
                .store(slot.clone(), ProgramValue::Pointer(target.clone())),
        );
        for index in 0..count {
            let memory = state.memory().clone().store(
                unrelated.clone(),
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                    index.into(),
                )),
            );
            state = state.with_memory(memory);
        }
        let read = |state: &ExecutionState| {
            Pointer::from_point_read(state.program_point().for_exact_read(), value_type, &slot)
        };
        let exact = read(&state);
        let (stored, work) = crate::instrumentation::measure_deterministic_work(|| {
            pointer_read_over_write_program_value(exact.address())
        });
        assert_eq!(stored, Some(target));
        let memory = state.memory().clone().store(
            slot.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(0u32.into())),
        );
        assert_eq!(
            pointer_read_over_write_program_value(read(&state.with_memory(memory)).address()),
            None
        );
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

#[test]
fn structural_read_comparison_forms_scale_with_selected_observations() {
    fn work(selected: u64, unrelated: u64) -> usize {
        let _session = VerificationSession::enter();
        let address = |index| Address::new(AddressBase::Heap(index), AddressOffset::constant(0));
        let mut memory = SymbolicMemory::new();
        for index in 0..selected + unrelated {
            memory = memory.store(
                address(index),
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                    37u32.into(),
                )),
            );
        }
        let memory = intern_memory(memory);
        let goals: Vec<_> = (0..selected)
            .map(|index| {
                let read = OldMachineTerm::read_named(
                    ProgramPoint::at(&memory),
                    Box::new(address(index)),
                    LoadKind::Int32,
                );
                let observed = IntegerTerm::from_machine(
                    MachineIntegerType::Int32,
                    crate::kernel::MachineOperandView::Old(&read),
                )
                .unwrap();
                Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::Equal
                        .condition(observed, IntegerTerm::constant_i64(37)),
                    true,
                )
            })
            .collect();
        // These observations own their reads; comparison must not need names.
        clear_load_variable_registry();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for goal in &goals {
                assert!(holds_by_read_over_write(goal));
            }
        });
        assert_eq!(load_variable_registry_len(), 0);
        work
    }
    let costs = [4, 8, 16, 32].map(|n| work(n, 0));
    assert!(costs[0] > 0);
    assert!(costs.windows(2).all(|p| p[1] <= 3 * p[0]), "{costs:?}");
    let ambient = [0, 8, 32, 128].map(|n| work(8, n));
    assert!(
        ambient.iter().all(|cost| *cost == ambient[0]),
        "{ambient:?}"
    );
}

/// A library value held in memory, such as a borrowed Rust iterator, is read
/// as an algebraic load; exact comparison reads it as the stored value, at a
/// cost in the reads compared and none in the memory's other cells.
#[test]
fn algebraic_read_comparison_forms_scale_with_selected_observations() {
    fn work(sample: u64, selected: u64, unrelated: u64) -> usize {
        let _session = VerificationSession::enter();
        let address = |index| {
            Address::new(
                AddressBase::Heap(1000 * sample + index),
                AddressOffset::constant(0),
            )
        };
        // A library instance, as Surface registers it: opaque, of fixed width.
        TypeParameterName::declare_library_instance("SliceIter<uint8>");
        let algebraic_type = AlgebraicType {
            rigid: true,
            name: "SliceIter<uint8>".into(),
            arguments: vec![],
            variants: std::sync::Arc::new([]),
            schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::new())),
        };
        let stored = |index| AlgebraicTerm {
            algebraic_type: algebraic_type.clone(),
            node: AlgebraicTermNode::Variable(Variable(991_000 + 1000 * sample + index)),
        };
        let mut memory = SymbolicMemory::new();
        for index in 0..selected + unrelated {
            memory = memory.store(
                address(index),
                ProgramValue::Parameter(Box::new(stored(index))),
            );
        }
        let memory = intern_memory(memory);
        let goals: Vec<_> = (0..selected)
            .map(|index| {
                let read = AlgebraicTerm {
                    algebraic_type: algebraic_type.clone(),
                    node: AlgebraicTermNode::MemoryLoad {
                        point: crate::kernel::ProgramPoint::at(&memory.clone()),
                        pointer: Box::new(address(index)),
                    },
                };
                Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::algebraic_equal(&read, &stored(index)),
                    true,
                )
            })
            .collect();
        let expected: Vec<_> = (0..selected)
            .map(|index| {
                let value = stored(index);
                Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::algebraic_equal(&value, &value),
                    true,
                )
            })
            .collect();
        // Appending a store can populate the storage key of a preceding cell.
        // Give the selected stored values the same initial key state in every
        // sample. The read predicates and comparison-form index remain cold.
        let mut keys = KernelTermImport::for_exact_field_inputs();
        for index in 0..selected {
            let root = keys.algebraic(&stored(index));
            crate::kernel::execution_value::storage_keys::algebraic_for_root(&root);
        }
        let (resolved, work) = crate::instrumentation::measure_deterministic_work(|| {
            goals
                .iter()
                .map(comparison_form)
                .collect::<Option<Vec<_>>>()
        });
        assert_eq!(resolved.as_ref(), Some(&expected));
        work
    }
    let costs = [4, 8, 16, 32].map(|n| work(n, n, 0));
    assert!(costs[0] > 0);
    assert!(costs.windows(2).all(|p| p[1] <= 3 * p[0]), "{costs:?}");
    let ambient = [0, 8, 32, 128].map(|n| work(100 + n, 8, n));
    assert!(
        ambient.iter().all(|cost| *cost == ambient[0]),
        "{ambient:?}"
    );
}

#[test]
fn slice_data_resolution_does_not_read_the_selected_counts_application_slots() {
    use crate::kernel::{PureFunctionArgument, SharedPureApplication};

    let work = [4, 16, 64].map(|arity| {
        let _session = VerificationSession::enter();
        let cell = Address::new("slice_data_read_cell".into(), AddressOffset::constant(0));
        let data = Pointer::new(
            Address::symbolic(Variable(1_006_496)),
            ProgramType::UInt8Pointer,
        );
        let stored = data
            .clone()
            .with_element_count(crate::kernel::MachineOperandView::Old(
                &OldMachineTerm::uint64_constant(7),
            ));
        let memory = SymbolicMemory::new()
            .with_block(
                "slice_data_read_cell",
                crate::kernel::WIDE_POINTER_BYTE_WIDTH,
            )
            .store(cell.clone(), ProgramValue::Pointer(stored.clone()));
        let point = ExecutionState::new().with_memory(memory).program_point();
        let read = Pointer::slice_read(point, &cell, stored.program_type());
        let application = SharedPureApplication::intern(
            "selected_count".into(),
            vec![PureFunctionArgument::Value(ProgramValue::Void); arity],
        );
        let count = KernelTerm::owned_written_machine_operand(
            MachineIntegerType::UInt64,
            OldMachineTerm::PureApplicationCount(application.clone()),
        );
        let side = read.clone().with_replaced_typed_count(count.clone());
        let exports = KernelTermExport::machine_export_count();
        let (resolved, work) = crate::instrumentation::measure_deterministic_work(|| {
            slice_read_side_over_write_value(&side).expect("selected slice data")
        });
        assert_eq!(resolved.as_ptr(), data);
        let written_pointer = resolved.shared().export().unwrap();
        assert_eq!(
            written_pointer.counted_application().unwrap().payload_id(),
            application.payload_id(),
        );
        let Some(WrittenWordSlot::Count(_, written)) = count.node().written_word_slot() else {
            panic!("written count slot");
        };
        assert!(written.get().is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

#[test]
fn slice_count_read_over_write_keeps_the_producer_after_written_output() {
    let costs = [4, 16, 64].map(|size| {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let mut count = KernelTerm::variable(
            KernelType::Program(ProgramType::UInt64),
            Variable(1_006_497),
        );
        for bits in 1..=size {
            count = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [count, KernelTerm::written_machine_literal(format, bits)],
            );
        }
        let cell = Address::new("stored_slice_count".into(), AddressOffset::constant(0));
        let data = Pointer::new(
            Address::symbolic(Variable(1_006_498)),
            ProgramType::UInt8Pointer,
        );
        let slice = data.shared().with_element_count(count.clone());
        let value = ExecutionValue::Shared(KernelTerm::shared_pointer_value(slice.clone()));
        let memory = SymbolicMemory::new()
            .with_block("stored_slice_count", crate::kernel::WIDE_POINTER_BYTE_WIDTH)
            .store_retained(cell.clone(), value.clone());
        let point = ExecutionState::new().with_memory(memory).program_point();
        let read = OldMachineTerm::read_named(point, cell, LoadKind::SliceCount);
        let inspect = |operand: MachineOperandView<'_>| {
            let MachineOperandView::Shared(selected) = operand else {
                panic!("retained slice count");
            };
            assert_eq!(selected, &count);
            Some(())
        };
        assert_eq!(with_read_over_write_operand(&read, inspect), Some(()));
        slice.export().unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            with_read_over_write_operand(&read, inspect)
        });
        assert_eq!(result, Some(()));
        assert_eq!(value.slice_length().unwrap().shared(), Some(&count));
        let root = KernelTerm::from_owned_machine_read(
            MachineIntegerType::UInt64,
            crate::kernel::WrittenMachineRead::from_word(read).unwrap(),
        );
        let retained = crate::kernel::RetainedUInt64::from_slice_count_root(&root)
            .expect("registered slice count");
        let value = read_over_write_execution_value(ProgramValue::UInt64(retained).into());
        assert_eq!(value.shared(), Some(&count));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work
    });
    assert_eq!(costs, [costs[0]; 3]);
}
