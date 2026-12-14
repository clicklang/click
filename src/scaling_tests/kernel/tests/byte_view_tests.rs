// Scaling tests of `src/kernel/tests/byte_view_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::{RetainedUInt32, test_terms::uint32_literal};

fn stored_word(bits: u32) -> ProgramValue {
    ProgramValue::UInt32(RetainedUInt32::from_exact_root(&uint32_literal(bits)).unwrap())
}

#[test]
fn byte_assembly_masks_symbolic_bytes_and_ignores_unrelated_memory() {
    use crate::kernel::eval::assemble_declared_uint32_after_byte_store as assemble;
    use crate::kernel::{
        KernelTerm, MachineBinaryOp as Op, MachineCastSpelling, MachineIntegerType as Ty,
        RetainedUInt8,
        test_terms::{int32_binary, int32_literal, machine_variable},
    };
    let mut samples = Vec::new();
    for size in [0, 64, 128, 512] {
        let mut memory = SymbolicMemory::new().with_declared_scalar_block(
            word(0).base.clone(),
            4,
            ProgramType::UInt32,
        );
        let bytes = [8000, 8001, 8002, 8003].map(|id| machine_variable(Ty::UInt8, Variable(id)));
        let byte_value = |byte| ProgramValue::UInt8(RetainedUInt8::from_exact_root(byte).unwrap());
        for (i, byte) in bytes[..3].iter().enumerate() {
            memory = memory.store(word(i as i64), byte_value(byte));
        }
        for index in 0..size {
            memory = memory.with_block(format!("global:other{index}"), 4).store(
                Address::new(
                    format!("global:other{index}").into(),
                    AddressOffset::constant(0),
                ),
                stored_word(index),
            );
        }
        let incoming = byte_value(&bytes[3]);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            assemble(&memory, &word(3), &incoming, Some(ByteOrder::Little))
        });
        let [low, second, third, high] = bytes.map(|byte| {
            KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                Ty::UInt8,
                Ty::Int32,
                byte,
            )
        });
        let expected =
            [(second, 8), (third, 16), (high, 24)]
                .into_iter()
                .fold(low, |word, (byte, shift)| {
                    int32_binary(
                        Op::BitwiseOr,
                        word,
                        int32_binary(Op::ShiftLeft, byte, int32_literal(shift)),
                    )
                });
        let result_word =
            RetainedUInt32::from_exact_root(&expected.with_machine_observation_type(Ty::UInt32))
                .unwrap();
        assert_eq!(result, Some((word(0), ProgramValue::UInt32(result_word))));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn containing_cell_lookup_work_is_independent_of_unrelated_cells() {
    let mut works = Vec::new();
    for unrelated in [8_u32, 32, 128, 512] {
        let mut memory = SymbolicMemory::new()
            .store(word(0), ProgramValue::uint64_literal(0x0102_0304_0506_0708));
        for index in 0..unrelated {
            memory = memory.store(
                Address::new(
                    AddressBase::from(format!("global:unrelated{index}").as_str()),
                    AddressOffset::constant(0),
                ),
                stored_word(index),
            );
            // Cells after the access in the same block are outside the range.
            memory = memory.store(word(8 + 4 * i64::from(index)), stored_word(index));
        }
        let (cell, work) = crate::instrumentation::measure_deterministic_work(|| {
            containing_integer_cell(&memory, &word(6), Some(ByteOrder::Little))
        });
        assert_eq!(cell.map(|cell| cell.byte), Some(6));
        works.push(work);
    }
    assert!(
        works.windows(2).all(|pair| pair[0] == pair[1]),
        "containing-cell lookup work grew with unrelated cells: {works:?}"
    );
}

#[test]
fn declared_word_read_representation_ignores_unrelated_memory() {
    use crate::kernel::{ProgramPoint, eval::declared_uint32_read_representation};
    let mut samples = Vec::new();
    for size in [8, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new().with_declared_scalar_block(
            word(0).base.clone(),
            4,
            ProgramType::UInt32,
        );
        for index in 0..size {
            memory = memory.with_block(format!("unrelated:{index}"), 4);
        }
        let point = ProgramPoint::of_memory(&memory);
        let (equation, work) = crate::instrumentation::measure_deterministic_work(|| {
            declared_uint32_read_representation(&point, &word(0), Some(ByteOrder::Little))
        });
        assert!(equation.is_some());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn containing_cell_lookup_keeps_compact_runs_compact() {
    let value = ProgramValue::uint64_literal(0x0102_0304_0506_0708);
    let absent = Address::new(
        AddressBase::from("global:other"),
        AddressOffset::constant(0),
    );
    let samples = [4, 16, 64, 256].map(|count| {
        let memory = SymbolicMemory::new()
            .with_constant_run(word(0), ProgramType::UInt64, count, value.clone())
            .expect("fresh memory holds a compact word run");
        let ((hit, miss), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                containing_integer_cell(&memory, &word(7), Some(ByteOrder::Little)),
                containing_integer_cell(&memory, &absent, Some(ByteOrder::Little)),
            )
        });
        assert_eq!(
            hit,
            Some(ContainingIntegerCell {
                pointer: word(0),
                value: value.clone(),
                byte: 7,
            })
        );
        assert_eq!(miss, None);
        work
    });
    assert_eq!(samples, [samples[0]; 4]);
}
