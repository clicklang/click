//! The little-endian byte view of integer cells: one-byte C loads and stores
//! inside a wider integer cell, and every case that must stay refused.

use super::*;
use crate::kernel::binary_node;
use crate::kernel::eval::{ContainingIntegerCell, containing_integer_cell, integer_cell_byte};
use crate::kernel::test_terms::*;

fn word(offset: i64) -> Address {
    Address::new(
        AddressBase::from("global:word"),
        AddressOffset::constant(offset),
    )
}

fn load_byte(
    memory: &SymbolicMemory,
    offset: i64,
    value_type: ProgramType,
    byte_order: Option<ByteOrder>,
) -> ExpressionOutcome {
    let paths = evaluate_memory_load_paths(
        memory,
        word(offset),
        value_type,
        Vec::new().into(),
        Vec::new(),
        &PureFactContext::new(),
        false,
        false,
        None,
        byte_order,
    );
    assert_eq!(paths.len(), 1, "{paths:?}");
    paths[0].outcome.clone()
}

fn store_byte(
    memory: SymbolicMemory,
    offset: i64,
    byte: ProgramValue,
    byte_order: ByteOrder,
) -> SymbolicMemory {
    let state = ExecutionState::new().with_memory(memory.clone());
    let state = if memory.requires_explicit_scalar_ownership(&word(0)) {
        state.with_resource_context(ResourceContext::new().unchecked_with_fact(
            ResourceFact::own_memory(int32_width_range(
                word(0),
                int32_literal(0),
                old_root(
                    MachineIntegerType::Int32,
                    memory.block_size(&word(0).base).unwrap(),
                ),
                1,
            )),
        ))
    } else {
        state
    };
    let value_type = if matches!(byte, ProgramValue::Int8(_)) {
        ProgramType::Int8
    } else {
        ProgramType::UInt8
    };
    let statement = ProgramStatement::TypedStore {
        access_class: None,
        pointer: ProgramExpression::value(ProgramValue::typed_pointer(
            word(offset),
            if value_type == ProgramType::Int8 {
                ProgramType::Int8Pointer
            } else {
                ProgramType::UInt8Pointer
            },
        )),
        value: ProgramExpression::value(byte),
        value_type,
        volatile: false,
        pointee_constant: false,
        source: Default::default(),
    };
    let paths = execute_execution_statement_paths(
        &state,
        &statement,
        &PureFactContext::new(),
        ExecutionContext::verify_loops(&ExecutionEnvironment::new().with_byte_order(byte_order)),
        &mut ExecutionBudget::new(),
    )
    .unwrap();
    assert_eq!(paths.len(), 1);
    let StatementOutcome::Normal(state) = &paths[0].outcome else {
        panic!("byte store should execute: {:?}", paths[0].outcome);
    };
    state.memory().clone()
}

fn uint8_constant(value: u32) -> ExpressionOutcome {
    ExpressionOutcome::Value(crate::kernel::uint8(value))
}

#[test]
fn byte_stores_complete_declared_uint32_and_preserve_byte_observations() {
    let mut memory = SymbolicMemory::new().with_declared_scalar_block(
        word(0).base.clone(),
        4,
        ProgramType::UInt32,
    );
    // Out-of-order stores must not treat a partial representation as a word.
    for (offset, byte) in [(3, 0xFF), (1, 0x80), (0, 0x11)] {
        memory = store_byte(
            memory,
            offset,
            crate::kernel::uint8(byte),
            ByteOrder::Little,
        );
        assert!(!matches!(
            memory.known_value(&word(0)),
            Some(ProgramValue::UInt32(_))
        ));
    }
    memory = store_byte(
        memory,
        2,
        crate::kernel::int8(0xFFFF_FFEEu32),
        ByteOrder::Little,
    );
    assert_eq!(
        memory.known_value(&word(0)),
        Some(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(0xFFEE_8011u32.into())
        ))
    );
    assert_eq!(memory.cells.len(), 1);
    for (offset, byte) in [(0, 0x11), (1, 0x80), (2, 0xEE), (3, 0xFF)] {
        assert_eq!(
            load_byte(&memory, offset, ProgramType::UInt8, Some(ByteOrder::Little)),
            uint8_constant(byte)
        );
    }
    memory = store_byte(memory, 1, crate::kernel::uint8(7u32), ByteOrder::Little);
    assert_eq!(
        memory.known_value(&word(0)),
        Some(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(0xFFEE_0711u32.into())
        ))
    );
}

#[test]
fn byte_assembly_refuses_untyped_other_types_missing_bytes_and_other_orders() {
    use crate::kernel::eval::assemble_declared_uint32_after_byte_store as assemble;
    let prefix = |mut memory: SymbolicMemory| {
        for byte in 0..3 {
            memory = memory.store(word(byte), crate::kernel::uint8(1u32));
        }
        memory
    };
    let typed = prefix(SymbolicMemory::new().with_declared_scalar_block(
        word(0).base.clone(),
        4,
        ProgramType::UInt32,
    ));
    let incoming = crate::kernel::uint8(2u32);
    assert!(assemble(&typed, &word(3), &incoming, Some(ByteOrder::Little)).is_some());
    for order in [None, Some(ByteOrder::Big)] {
        assert!(assemble(&typed, &word(3), &incoming, order).is_none());
    }
    for memory in [
        prefix(SymbolicMemory::new().with_block(word(0).base.clone(), 4)),
        prefix(SymbolicMemory::new().with_declared_scalar_block(
            word(0).base.clone(),
            4,
            ProgramType::Int32,
        )),
        prefix(SymbolicMemory::new().with_declared_scalar_block(
            word(0).base.clone(),
            8,
            ProgramType::UInt64,
        )),
        SymbolicMemory::new()
            .with_declared_scalar_block(word(0).base.clone(), 4, ProgramType::UInt32)
            .store(word(0), crate::kernel::uint8(1u32)),
        typed.without_local_block(&word(0).base),
    ] {
        assert!(assemble(&memory, &word(3), &incoming, Some(ByteOrder::Little)).is_none());
    }
    assert!(assemble(&typed, &word(4), &incoming, Some(ByteOrder::Little)).is_none());
    assert!(
        assemble(
            &typed,
            &word(3),
            &ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                2u32.into()
            )),
            Some(ByteOrder::Little)
        )
        .is_none()
    );
}

/// Whether a load produced a constant byte, which only the byte view (or an
/// exact one-byte cell) can do in these memories.
fn is_constant_byte(outcome: &ExpressionOutcome) -> bool {
    matches!(outcome, ExpressionOutcome::Value(ProgramValue::UInt8(literal_word)) if matches!(crate::kernel::MachineOperandView::Shared(literal_word.operand_root()).written_literal_bits(), Some((crate::kernel::MachineIntegerType::Int8 | crate::kernel::MachineIntegerType::UInt8 | crate::kernel::MachineIntegerType::Int16 | crate::kernel::MachineIntegerType::UInt16 | crate::kernel::MachineIntegerType::Int128 | crate::kernel::MachineIntegerType::UInt128, _))))
}

fn is_load_type_mismatch(outcome: &ExpressionOutcome) -> bool {
    matches!(
        outcome,
        ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch { .. })
    )
}

#[test]
fn byte_loads_read_each_little_endian_byte_of_a_constant_uint32_cell() {
    let memory = SymbolicMemory::new().store(
        word(0),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            0x4433_2211.into(),
        )),
    );
    for (offset, expected) in [(0, 0x11), (1, 0x22), (2, 0x33), (3, 0x44)] {
        assert_eq!(
            load_byte(&memory, offset, ProgramType::UInt8, Some(ByteOrder::Little)),
            uint8_constant(expected),
            "byte {offset}"
        );
    }
}

#[test]
fn byte_loads_read_each_little_endian_byte_of_constant_64_bit_cells() {
    let bits = 0x8877_6655_4433_2211_u64;
    for cell in [
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(bits)),
        ProgramValue::int64_literal(bits as i64),
    ] {
        let memory = SymbolicMemory::new().store(word(0), cell.clone());
        for offset in 0..8 {
            assert_eq!(
                load_byte(&memory, offset, ProgramType::UInt8, Some(ByteOrder::Little)),
                uint8_constant(((bits >> (8 * offset)) & 0xFF) as u32),
                "{cell:?} byte {offset}"
            );
        }
    }
}

#[test]
fn byte_loads_of_symbolic_cells_extract_the_shifted_masked_byte() {
    let value = int32_var(Variable(7301));
    let memory = SymbolicMemory::new().store(
        word(0),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(old_word(
            &value.clone(),
        ))),
    );
    assert_eq!(
        load_byte(&memory, 2, ProgramType::UInt8, Some(ByteOrder::Little)),
        // A byte view is the byte's native `uint8` term.
        ExpressionOutcome::Value(ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_written_word(OldMachineTerm::machine_integer_cast(
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt8,
                binary_node!(
                    UInt32,
                    ShiftRight,
                    old_word(&value.clone()),
                    old_word(&uint32_literal(16)),
                ),
            ))
        ))
    );

    let wide = int32_var(Variable(7302));
    let memory = SymbolicMemory::new().store(
        word(0),
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(wide.clone())),
    );
    assert_eq!(
        load_byte(&memory, 5, ProgramType::UInt8, Some(ByteOrder::Little)),
        ExpressionOutcome::Value(ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_written_word(OldMachineTerm::machine_integer_cast(
                MachineIntegerType::UInt64,
                MachineIntegerType::UInt8,
                OldMachineTerm::written_binary(
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::ShiftRight,
                    old_word(&wide),
                    old_word(&uint64_literal(40))
                ),
            ))
        ))
    );

    // The same extraction folds to the byte once the value is known.
    let cell = ContainingIntegerCell {
        pointer: word(0),
        value: ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            0xA1B2_C3D4.into(),
        )),
        byte: 1,
    };
    assert_eq!(
        integer_cell_byte(&cell.value, cell.byte),
        Some(crate::kernel::KernelTerm::written_machine_literal(
            MachineIntegerType::UInt8,
            0xC3
        ))
    );
}

#[test]
fn unsigned_byte_view_keeps_a_selected_uint64_read_cold() {
    use crate::kernel::{KernelMemoryRead, KernelTermExport, MachineOperandView, RetainedUInt64};

    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let selected = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(7304));
    let kind = LoadKind::Bits64;
    let read = KernelMemoryRead::at(selected.clone(), &source).written_read(kind);
    let value = ProgramValue::UInt64(RetainedUInt64::from_read(read).unwrap());
    let storage = word(0);
    let memory = SymbolicMemory::new().store(storage.clone(), value);
    let exports = KernelTermExport::machine_export_count();

    let byte = crate::kernel::eval::known_integer_byte(
        &memory,
        &storage.offset_by_bytes(5),
        Some(ByteOrder::Little),
    )
    .expect("retained byte");
    let (_, _, MachineIntegerType::UInt8, shifted) = byte.operand_view().cast().unwrap() else {
        panic!("expected byte conversion");
    };
    let Some((MachineIntegerType::UInt64, MachineBinaryOp::ShiftRight, [operand, count])) =
        shifted.binary()
    else {
        panic!("expected unsigned byte shift");
    };
    assert_eq!(
        count.written_literal_bits(),
        Some((MachineIntegerType::UInt64, 40))
    );
    let (point, cell, actual_kind) = operand.written_read_parts().expect("selected read");
    assert!(point.written_read_key() == selected.written_read_key());
    assert_eq!((cell, actual_kind), (&source, kind));
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let ExpressionOutcome::Value(ProgramValue::UInt8(loaded)) =
        load_byte(&memory, 5, ProgramType::UInt8, Some(ByteOrder::Little))
    else {
        panic!("expected loaded byte");
    };
    assert_eq!(loaded, byte);
    assert!(matches!(
        loaded.operand_view(),
        MachineOperandView::Shared(_)
    ));
    assert!(is_load_type_mismatch(&load_byte(
        &memory,
        5,
        ProgramType::Int8,
        Some(ByteOrder::Little)
    )));
}

#[test]
fn signed_byte_loads_sign_extend_a_constant_byte_and_refuse_a_symbolic_one() {
    let memory = SymbolicMemory::new().store(
        word(0),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            0x0000_7F80.into(),
        )),
    );
    assert_eq!(
        load_byte(&memory, 0, ProgramType::Int8, Some(ByteOrder::Little)),
        ExpressionOutcome::Value(crate::kernel::int8(0xFFFF_FF80))
    );
    assert_eq!(
        load_byte(&memory, 1, ProgramType::Int8, Some(ByteOrder::Little)),
        ExpressionOutcome::Value(crate::kernel::int8(0x7F))
    );
    let symbolic = SymbolicMemory::new().store(
        word(0),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(old_word(
            &int32_var(Variable(7303)),
        ))),
    );
    assert!(is_load_type_mismatch(&load_byte(
        &symbolic,
        1,
        ProgramType::Int8,
        Some(ByteOrder::Little)
    )));
}

#[test]
fn byte_stores_update_the_containing_uint32_cell_in_place() {
    for (offset, expected) in [
        (0, 0x4433_22AB_u32),
        (1, 0x4433_AB11),
        (2, 0x44AB_2211),
        (3, 0xAB33_2211),
    ] {
        let memory = SymbolicMemory::new().store(
            word(0),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0x4433_2211.into(),
            )),
        );
        let after = store_byte(
            memory,
            offset,
            crate::kernel::uint8(0xABu32),
            ByteOrder::Little,
        );
        assert_eq!(
            after.known_value(&word(0)),
            Some(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(old_word(&int32_literal(
                    expected
                )))
            )),
            "byte {offset}"
        );
        // The updated cell is the only description of this storage.
        for other in 1..4 {
            assert_eq!(after.known_value(&word(other)), None, "byte {offset}");
        }
        assert_eq!(
            load_byte(&after, offset, ProgramType::UInt8, Some(ByteOrder::Little)),
            uint8_constant(0xAB)
        );
    }
}

#[test]
fn byte_stores_update_the_containing_uint64_cell_in_place() {
    let bits = 0x8877_6655_4433_2211_u64;
    for offset in 0..8 {
        let memory = SymbolicMemory::new().store(
            word(0),
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(bits)),
        );
        let after = store_byte(memory, offset, crate::kernel::uint8(0), ByteOrder::Little);
        assert_eq!(
            after.known_value(&word(0)),
            Some(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::literal(bits & !(0xFF << (8 * offset)))
            )),
            "byte {offset}"
        );
    }
}

#[test]
fn uint64_byte_update_keeps_the_selected_unsigned_byte_cold() {
    use crate::kernel::eval::integer_cell_with_byte;
    use crate::kernel::{
        KernelMemoryRead, KernelTermExport, MachineCastSpelling, MachineOperandView, RetainedUInt8,
        RetainedUInt64,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let selected = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(7304));
    let read = KernelMemoryRead::at(selected.clone(), &source).written_read(LoadKind::UInt8);
    let stored = ProgramValue::UInt8(RetainedUInt8::from_read(read.clone()).unwrap());
    let original = 0x8877_6655_4433_2211_u64;
    let cell = ContainingIntegerCell {
        pointer: word(0),
        value: ProgramValue::UInt64(RetainedUInt64::literal(original)),
        byte: 5,
    };
    let exports = KernelTermExport::machine_export_count();

    let Some(ProgramValue::UInt64(updated)) = integer_cell_with_byte(&cell, &stored) else {
        panic!("expected retained word");
    };
    let (_, MachineBinaryOp::BitwiseOr, [_, shifted]) =
        MachineOperandView::Shared(updated.operand_root())
            .binary()
            .unwrap()
    else {
        panic!("expected byte and original word");
    };
    let (_, MachineBinaryOp::ShiftLeft, [widened, shift]) = shifted.binary().unwrap() else {
        panic!("expected byte shift");
    };
    assert_eq!(
        shift.written_literal_bits(),
        Some((MachineIntegerType::UInt64, 40))
    );
    let (MachineCastSpelling::UInt64From32, _, _, widened) = widened.cast().unwrap() else {
        panic!("expected unsigned extension");
    };
    let (_, MachineIntegerType::UInt8, MachineIntegerType::Int32, byte) = widened.cast().unwrap()
    else {
        panic!("expected unsigned byte widening");
    };
    let (point, pointer, kind) = byte.written_read_parts().expect("selected byte read");
    assert!(point.written_read_key() == selected.written_read_key());
    assert_eq!((pointer, kind), (&source, LoadKind::UInt8));
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let native_byte = OldMachineTerm::machine_integer_cast(
        MachineIntegerType::UInt8,
        MachineIntegerType::Int32,
        read.into_word(),
    );
    let expected = machine_arithmetic(
        MachineIntegerType::UInt64,
        crate::kernel::MachineBinaryOp::BitwiseOr,
        uint64_literal(original & !(0xff << 40)),
        machine_binary(
            MachineIntegerType::UInt64,
            crate::kernel::MachineBinaryOp::ShiftLeft,
            convert(
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt64,
                old_root(MachineIntegerType::Int32, &native_byte),
            ),
            uint64_literal(40),
        ),
    );
    assert_eq!(updated, RetainedUInt64::from_exact_root(&expected).unwrap());

    let memory = SymbolicMemory::new().store(word(0), cell.value);
    let after = store_byte(memory, 5, stored, ByteOrder::Little);
    assert_eq!(
        after.known_value(&word(0)),
        Some(ProgramValue::UInt64(updated))
    );
}

#[test]
fn byte_stores_into_a_symbolic_uint32_cell_keep_the_other_bytes() {
    let value = int32_var(Variable(7304));
    let memory = SymbolicMemory::new().store(
        word(0),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(old_word(
            &value.clone(),
        ))),
    );
    let after = store_byte(memory, 1, crate::kernel::uint8(0x5Au32), ByteOrder::Little);
    assert_eq!(
        after.known_value(&word(0)),
        Some(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(old_word(&int32_binary(
                crate::kernel::MachineBinaryOp::BitwiseOr,
                int32_binary(
                    crate::kernel::MachineBinaryOp::BitwiseAnd,
                    value,
                    int32_literal(0xFFFF_00FF),
                ),
                int32_literal(0x5A00),
            )))
        ))
    );
}

#[test]
fn big_endian_and_uninstalled_byte_orders_have_no_byte_view() {
    let memory = SymbolicMemory::new().store(
        word(0),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            0x4433_2211.into(),
        )),
    );
    for byte_order in [Some(ByteOrder::Big), None] {
        assert!(is_load_type_mismatch(&load_byte(
            &memory,
            0,
            ProgramType::UInt8,
            byte_order
        )));
        assert!(
            !is_constant_byte(&load_byte(&memory, 1, ProgramType::UInt8, byte_order)),
            "{byte_order:?}"
        );
        assert_eq!(containing_integer_cell(&memory, &word(1), byte_order), None);
    }
    // A big-endian store keeps today's behavior: the wider cell is forgotten.
    let after = store_byte(memory, 1, crate::kernel::uint8(0xABu32), ByteOrder::Big);
    assert_eq!(after.known_value(&word(0)), None);
    assert_eq!(
        after.known_value(&word(1)),
        Some(crate::kernel::uint8(0xAB))
    );
}

#[test]
fn pointer_cells_have_no_byte_view() {
    let target = Address::new(
        AddressBase::from("global:target"),
        AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new().store(
        word(0),
        ProgramValue::typed_pointer(target, ProgramType::Int32Pointer),
    );
    for offset in [0, 1, 7] {
        assert_eq!(
            containing_integer_cell(&memory, &word(offset), Some(ByteOrder::Little)),
            None
        );
        let outcome = load_byte(&memory, offset, ProgramType::UInt8, Some(ByteOrder::Little));
        assert!(!is_constant_byte(&outcome), "byte {offset}: {outcome:?}");
        if offset == 0 {
            assert!(is_load_type_mismatch(&outcome), "{outcome:?}");
        }
    }
    let after = store_byte(memory, 1, crate::kernel::uint8(0), ByteOrder::Little);
    assert_eq!(after.known_value(&word(0)), None);
}

#[test]
fn a_one_byte_cell_is_read_as_its_own_access() {
    let memory = SymbolicMemory::new().store(word(1), crate::kernel::uint8(9));
    assert_eq!(
        containing_integer_cell(&memory, &word(1), Some(ByteOrder::Little)),
        None
    );
    assert_eq!(
        load_byte(&memory, 1, ProgramType::UInt8, Some(ByteOrder::Little)),
        uint8_constant(9)
    );
}

/// Rule K5: a typed 32-bit read of a cell of the other signedness is the
/// sign cast σ of the stored word, which folds a constant (`4294967295u`
/// reads as `-1`) and keeps an explicit σ of a symbolic word; a read at the
/// stored signedness is the stored value. A load term answered from the
/// cell is that same value (`LoadKind::read_cell`, R-mem through σ): only
/// the stored kind reads the stored term itself.
#[test]
fn a_32_bit_read_of_the_other_signedness_is_the_sign_cast_of_the_word() {
    use MachineIntegerType::{Int32, UInt32};
    let constant = int32_literal(u32::MAX);
    let variable = int32_var(Variable(613_101));
    for term in [constant, variable] {
        for (stored, read, cast) in [
            (Int32, Int32, None),
            (UInt32, UInt32, None),
            (Int32, UInt32, Some((Int32, UInt32))),
            (UInt32, Int32, Some((UInt32, Int32))),
        ] {
            let cell = stored
                .value_from_term(old_word(&term.clone()))
                .expect("written cell");
            let expected = match cast {
                None => old_word(&term),
                Some((source, destination)) => {
                    OldMachineTerm::sign_cast32(source, destination, old_word(&term.clone()))
                }
            };
            assert_eq!(
                read.program_type().read_cell(&cell),
                read.value_from_term(expected.clone()),
                "{stored:?} cell read at {read:?}"
            );
            // A load term answered from the cell is the same value: σ of
            // the stored word at the other signedness (R-mem), never the
            // stored word itself.
            let kind = LoadKind::of_type(read.program_type()).unwrap();
            assert_eq!(
                kind.reads_value(&cell),
                cast.is_none(),
                "{stored:?} cell, {read:?} load term"
            );
            assert_eq!(
                kind.read_cell(&cell),
                read.value_from_term(expected.clone())
            );
            if matches!(
                view(&term).written_literal_bits(),
                Some((crate::kernel::MachineIntegerType::Int32, _))
            ) && cast.is_some()
            {
                assert_eq!(expected.constant32(), Some(u32::MAX));
            }
        }
    }
    assert_eq!(
        LoadKind::of_type(ProgramType::UInt32),
        Some(LoadKind::UInt32)
    );
    assert_eq!(LoadKind::of_type(ProgramType::Int32), Some(LoadKind::Int32));
    assert_eq!(
        LoadKind::of_type(ProgramType::Int32Pointer),
        Some(LoadKind::Int32)
    );
}

/// C11 6.5p7: a character load of a one-byte cell of the other signedness
/// reads the same eight bits. Constants fold to the reinterpreted value in
/// both directions; a symbolic cell keeps an explicit modular conversion of
/// its own term, never a fresh unrelated value.
#[test]
fn character_loads_read_a_one_byte_cell_of_the_other_signedness_as_its_bits() {
    let int8 = |value: i8| crate::kernel::int8(value as i32 as u32);
    let uint8 = |value: u8| crate::kernel::uint8(u32::from(value));
    for byte in [0u8, 1, 0x7F, 0x80, 0xC8, 0xFF] {
        assert_eq!(
            ProgramType::UInt8.read_cell(&int8(byte as i8)),
            Some(uint8(byte))
        );
        assert_eq!(
            ProgramType::Int8.read_cell(&uint8(byte)),
            Some(int8(byte as i8))
        );
        assert_eq!(
            ProgramType::Int8.read_cell(&int8(byte as i8)),
            Some(int8(byte as i8))
        );
        assert_eq!(
            LoadKind::UInt8.read_cell(&int8(byte as i8)),
            Some(uint8(byte))
        );
        assert_eq!(
            LoadKind::Int8.read_cell(&uint8(byte)),
            Some(int8(byte as i8))
        );
    }
    let original = crate::kernel::RetainedInt8::variable(Variable(613_001));
    let exports = KernelTermExport::machine_export_count();
    let unsigned = ProgramType::UInt8
        .read_cell(&ProgramValue::Int8(original.clone()))
        .unwrap();
    let ProgramValue::UInt8(cast) = &unsigned else {
        panic!("unsigned 8-bit cell")
    };
    assert!(matches!(cast.operand_root().node(),
        KernelTermNode::MachineCast { source: MachineIntegerType::Int8, destination: MachineIntegerType::UInt8, operand, .. }
        if operand == original.operand_root()));
    let Some(ProgramValue::Int8(round_trip)) = ProgramType::Int8.read_cell(&unsigned) else {
        panic!("a signed 8-bit round trip")
    };
    assert_eq!(round_trip.operand_root(), original.operand_root());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    // No other cell gains a character view: wider integers go through the
    // byte view, and bool, pointer, and float cells stay refused. A wider
    // load reads only a cell of its own width.
    for (load, stored) in [
        (ProgramType::UInt8, crate::kernel::int16(1)),
        (ProgramType::Int8, ProgramValue::bool_constant(true)),
        (
            ProgramType::UInt8,
            crate::kernel::float32(crate::kernel::FloatWord::int32_bits(0)),
        ),
        (ProgramType::Int16, crate::kernel::uint8(1)),
        (ProgramType::Int32, crate::kernel::int16(1)),
        (
            ProgramType::UInt64,
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::literal(1)),
        ),
        (ProgramType::UInt16, crate::kernel::int8(1)),
    ] {
        assert_eq!(load.read_cell(&stored), None, "{load:?} of {stored:?}");
    }
}

/// C11 6.5p7 and GCC's `-Wpointer-sign`: a 16-, 32-, or 64-bit load of a
/// cell of the same width and the other signedness reads the same bits.
/// Constants fold in both directions; a symbolic 16-bit cell keeps an
/// explicit modular conversion, a 32-bit word is the same term under the
/// other tag, and a 64-bit word uses the bit-preserving carrier conversion.
#[test]
fn integer_loads_read_a_cell_of_the_other_signedness_as_its_bits() {
    let int16 = |value: i16| crate::kernel::int16(value as i32 as u32);
    let uint16 = |value: u16| crate::kernel::uint16(u32::from(value));
    for half in [0u16, 1, 0x7FFF, 0x8000, 0xFFC8, 0xFFFF] {
        assert_eq!(
            ProgramType::UInt16.read_cell(&int16(half as i16)),
            Some(uint16(half))
        );
        assert_eq!(
            ProgramType::Int16.read_cell(&uint16(half)),
            Some(int16(half as i16))
        );
        assert_eq!(
            LoadKind::UInt16.read_cell(&int16(half as i16)),
            Some(uint16(half))
        );
        assert_eq!(
            LoadKind::Int16.read_cell(&uint16(half)),
            Some(int16(half as i16))
        );
    }
    for word in [0u32, 1, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF] {
        let bits = int32_literal(word);
        assert_eq!(
            ProgramType::UInt32.read_cell(&int32_value(bits.clone())),
            Some(uint32(bits.clone()))
        );
        assert_eq!(
            ProgramType::Int32.read_cell(&ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::literal(u128::from(word))
            )),
            Some(int32_value(bits))
        );
    }
    for word in [
        0u64,
        1,
        0x7FFF_FFFF_FFFF_FFFF,
        0x8000_0000_0000_0000,
        u64::MAX,
    ] {
        assert_eq!(
            ProgramType::UInt64.read_cell(&ProgramValue::int64_literal(word as i64)),
            Some(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::literal(word)
            ))
        );
        assert_eq!(
            ProgramType::Int64.read_cell(&ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::literal(word)
            )),
            Some(ProgramValue::int64_literal(word as i64))
        );
    }
    let original = crate::kernel::RetainedInt16::variable(Variable(613_002));
    let exports = KernelTermExport::machine_export_count();
    let unsigned = ProgramType::UInt16
        .read_cell(&ProgramValue::Int16(original.clone()))
        .unwrap();
    let ProgramValue::UInt16(cast) = &unsigned else {
        panic!("unsigned 16-bit cell")
    };
    assert!(matches!(cast.operand_root().node(),
        KernelTermNode::MachineCast { source: MachineIntegerType::Int16, destination: MachineIntegerType::UInt16, operand, .. }
        if operand == original.operand_root()));
    let Some(ProgramValue::Int16(round_trip)) = ProgramType::Int16.read_cell(&unsigned) else {
        panic!("a signed 16-bit round trip")
    };
    assert_eq!(round_trip.operand_root(), original.operand_root());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let variable = int64_var(Variable(613_002));
    let Some(ProgramValue::Int64(round_trip)) = ProgramType::UInt64
        .read_cell(&ProgramValue::Int64(
            crate::kernel::RetainedInt64::from_test_root(variable.clone()),
        ))
        .and_then(|value| ProgramType::Int64.read_cell(&value))
    else {
        panic!("a 64-bit round trip reads a signed word");
    };
    assert_eq!(
        round_trip,
        crate::kernel::RetainedInt64::from_test_root(variable)
    );
}

#[test]
fn a_symbolic_word_cell_keeps_both_sign_casts_without_written_output() {
    use MachineIntegerType::{Int32, UInt32};
    let _session = crate::kernel::VerificationSession::enter();
    let original = crate::kernel::RetainedInt32::variable(Variable(613_003));
    let exports = KernelTermExport::machine_export_count();
    let unsigned = ProgramType::UInt32
        .read_cell(&ProgramValue::Int32(original.clone()))
        .unwrap();
    let Some(ProgramValue::Int32(result)) = ProgramType::Int32.read_cell(&unsigned) else {
        panic!("a signed 32-bit round trip")
    };
    let KernelTermNode::MachineCast {
        source: UInt32,
        destination: Int32,
        operand,
        ..
    } = result.operand_root().node()
    else {
        panic!("outer signed cast")
    };
    let KernelTermNode::MachineCast {
        source: Int32,
        destination: UInt32,
        operand,
        ..
    } = operand.node()
    else {
        panic!("inner unsigned cast")
    };
    assert_eq!(operand, original.operand_root());
    assert!(!original.operand_root().has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

/// The execution load path applies the rule: a cell stored as `signed char`
/// is read through `unsigned char` as its bits, and the reverse.
#[test]
fn execution_loads_read_character_cells_of_the_other_signedness() {
    let memory = SymbolicMemory::new()
        .store(word(0), crate::kernel::int8(-56i32 as u32))
        .store(word(1), crate::kernel::uint8(200));
    assert_eq!(
        load_byte(&memory, 0, ProgramType::UInt8, Some(ByteOrder::Little)),
        ExpressionOutcome::Value(crate::kernel::uint8(200))
    );
    assert_eq!(
        load_byte(&memory, 1, ProgramType::Int8, Some(ByteOrder::Little)),
        ExpressionOutcome::Value(crate::kernel::int8(-56i32 as u32))
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/tests/byte_view_tests.rs");
}

#[test]
fn declared_word_assembly_requires_four_complete_indexed_bytes() {
    let _session = crate::kernel::VerificationSession::enter();
    let slot = SymbolicMemory::local_pointer("packed");
    let start = ExecutionState::new().with_memory(
        SymbolicMemory::new().with_declared_scalar_block(slot.base.clone(), 4, ProgramType::UInt32),
    );
    let mut state = start.clone();
    let assembled = |state: &ExecutionState, order| {
        crate::kernel::eval::indexed_uint32_byte_read(&state.program_point(), &slot, order)
    };
    for (byte, bits) in [17, 128, 238, 255].into_iter().enumerate() {
        assert!(assembled(&state, Some(ByteOrder::Little)).is_none());
        let memory = state.memory().clone().store(
            slot.offset_by_bytes(byte as u32),
            crate::kernel::uint8(bits),
        );
        state = state.with_memory(memory);
    }
    let (ProgramValue::UInt32(_), facts) =
        assembled(&state, Some(ByteOrder::Little)).expect("four complete byte stores")
    else {
        panic!("the packed value has uint32 type");
    };
    assert_eq!(facts.len(), 4);
    assert!(assembled(&state, Some(ByteOrder::Big)).is_none());
}

#[test]
fn declared_word_read_representation_is_typed_live_and_state_specific() {
    use crate::kernel::{ProgramPoint, eval::declared_uint32_read_representation};

    let representation = |memory: &SymbolicMemory, address: &Address, order| {
        declared_uint32_read_representation(&ProgramPoint::of_memory(memory), address, order)
    };
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new().with_declared_scalar_block(
        word(0).base.clone(),
        4,
        ProgramType::UInt32,
    );
    let first = representation(&memory, &word(0), Some(ByteOrder::Little)).unwrap();
    assert_eq!(
        first.machine_comparison_kind(),
        Some((MachineIntegerType::UInt32, CompareRelation::Equal, true))
    );
    let Proposition::ConditionIs(_condition, true) = &first else {
        panic!("expected a word read equation");
    };

    let changed = memory.clone().store(word(0), crate::kernel::uint32(7u32));
    let second = representation(&changed, &word(0), Some(ByteOrder::Little)).unwrap();
    assert_ne!(first, second, "a write must change the byte observations");
    for order in [None, Some(ByteOrder::Big)] {
        assert!(representation(&memory, &word(0), order).is_none());
    }
    for unsupported in [
        SymbolicMemory::new().with_block(word(0).base.clone(), 4),
        SymbolicMemory::new().with_declared_scalar_block(
            word(0).base.clone(),
            4,
            ProgramType::Int32,
        ),
        SymbolicMemory::new().with_declared_scalar_block(
            word(0).base.clone(),
            8,
            ProgramType::UInt64,
        ),
        memory.clone().without_local_block(&word(0).base),
    ] {
        assert!(representation(&unsupported, &word(0), Some(ByteOrder::Little)).is_none());
    }
    assert!(representation(&memory, &word(1), Some(ByteOrder::Little)).is_none());
}
