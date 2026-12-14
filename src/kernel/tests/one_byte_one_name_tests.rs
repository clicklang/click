//! Byte reads at their own types: the `int8` and `uint8` reads of one byte
//! are two loads, neither a conversion of the other, related by the native
//! 8-bit sign cast when they read the same byte (R-mem).

use super::*;
use crate::kernel::test_terms::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

fn byte(offset: i64) -> Address {
    Address::new(
        AddressBase::from("global:bytes"),
        AddressOffset::constant(offset),
    )
}

fn read(offset: i64, kind: LoadKind) -> KernelTerm {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let format = kind.written_integer_format().expect("an integer load kind");
    old_root(
        format,
        &OldMachineTerm::memory_read(memory, byte(offset), kind),
    )
}

fn constant(format: MachineIntegerType, value: i64) -> KernelTerm {
    let bits = format.format().bits();
    machine_literal(format, value as u128 & ((1u128 << bits) - 1))
}

fn equal(
    format: MachineIntegerType,
    left: KernelTerm,
    right: KernelTerm,
) -> crate::kernel::StoredConditionTerm {
    crate::kernel::StoredConditionTerm::machine_compare(
        format,
        CompareRelation::Equal,
        [view(&left), view(&right)],
    )
}

/// The signed/unsigned pairs every byte test checks: both halves of the
/// range and both of its ends.
const BYTE_PAIRS: [(i64, i64); 7] = [
    (0, 0),
    (7, 7),
    (127, 127),
    (-128, 128),
    (-56, 200),
    (-1, 255),
    (-2, 254),
];

#[test]
fn a_signed_byte_read_is_its_own_load() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let signed = crate::kernel::test_terms::read_word(
        crate::kernel::ProgramPoint::at(&memory),
        byte(0),
        LoadKind::Int8,
    );
    let operand = crate::kernel::test_terms::view(&signed);
    let (_, pointer, kind) = operand.written_read_parts().expect("a direct byte read");
    assert_eq!((pointer, kind), (&byte(0), LoadKind::Int8));
    assert!(operand.cast().is_none());
    assert_ne!(
        crate::kernel::test_terms::canonical_load(memory.clone(), &byte(0), LoadKind::Int8),
        crate::kernel::test_terms::canonical_load(memory, &byte(0), LoadKind::UInt8)
    );
    let (name, _) = crate::kernel::test_terms::name_integer_read(&signed);
    assert_eq!(
        crate::kernel::eval::registered_load_kind_for_variable(&name),
        Some(LoadKind::Int8)
    );
    assert!(!signed.has_cached_machine_leaf());
    // The native sign cast still folds a constant: the byte 0xC8 is -56.
    assert_eq!(
        OldMachineTerm::signed_byte(old_word(&constant(MachineIntegerType::UInt8, 0xC8))),
        old_word(&constant(MachineIntegerType::Int8, -56))
    );
}

#[test]
fn signed_and_unsigned_symbolic_reads_of_one_byte_are_two_loads() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new()
        .with_block("global:bytes", 4)
        .store(byte(1), crate::kernel::uint8(7));
    let read = |value_type| {
        let paths = evaluate_memory_load_paths(
            &memory,
            byte(0),
            value_type,
            Vec::new().into(),
            Vec::new(),
            &PureFactContext::new(),
            false,
            false,
            None,
            None,
        );
        assert_eq!(paths.len(), 1);
        match &paths[0].outcome {
            ExpressionOutcome::Value(value) => value.clone(),
            other => panic!("{other:?}"),
        }
    };
    assert!(matches!(read(ProgramType::UInt8), ProgramValue::UInt8(_)));
    let ProgramValue::Int8(signed) = read(ProgramType::Int8) else {
        panic!("a signed byte read is int8");
    };
    assert_eq!(
        signed
            .export_written_word()
            .expect("written signed byte")
            .signed_byte_operand(),
        None,
    );
}

/// R-mem: a constant known of either read of a byte decides the other, and
/// refutes every other value.
#[test]
fn a_byte_constant_decides_the_other_read_of_its_byte() {
    use MachineIntegerType::{Int8, UInt8};
    let _session = crate::kernel::VerificationSession::enter();
    let unsigned = read(0, LoadKind::UInt8);
    let signed = read(0, LoadKind::Int8);
    for (signed_value, unsigned_value) in BYTE_PAIRS {
        let from_signed = PureFactContext::new().assume_condition_field(
            equal(Int8, signed.clone(), constant(Int8, signed_value)),
            true,
        );
        assert_eq!(
            from_signed.decide_boolean_operand(
                equal(UInt8, unsigned.clone(), constant(UInt8, unsigned_value)).producer_view()
            ),
            Some(true),
            "int8 read == {signed_value}"
        );
        assert_eq!(
            from_signed.decide_boolean_operand(
                equal(
                    UInt8,
                    unsigned.clone(),
                    constant(UInt8, (unsigned_value + 1) % 256)
                )
                .producer_view()
            ),
            Some(false)
        );
        let from_unsigned = PureFactContext::new().assume_condition_field(
            equal(UInt8, unsigned.clone(), constant(UInt8, unsigned_value)),
            true,
        );
        assert_eq!(
            from_unsigned.decide_boolean_operand(
                equal(Int8, signed.clone(), constant(Int8, signed_value)).producer_view()
            ),
            Some(true),
            "uint8 read == {unsigned_value}"
        );
    }
}

/// R-mem relates only reads of the same byte: a fact about one byte's read
/// decides nothing about another byte's.
#[test]
fn reads_of_different_bytes_are_not_related() {
    use MachineIntegerType::{Int8, UInt8};
    let _session = crate::kernel::VerificationSession::enter();
    let context = PureFactContext::new().assume_condition_field(
        equal(UInt8, read(0, LoadKind::UInt8), constant(UInt8, 200)),
        true,
    );
    assert_eq!(
        context.decide_boolean_operand(
            equal(Int8, read(1, LoadKind::Int8), constant(Int8, -56)).producer_view()
        ),
        None
    );
}

/// The native sign cast is a bijection at eight bits (R0), so a constant of
/// a conversion decides its operand whatever the operand is: every 8-bit
/// value is canonical.
#[test]
fn a_native_sign_cast_constant_decides_its_operand() {
    use MachineIntegerType::{Int8, UInt8};
    let _session = crate::kernel::VerificationSession::enter();
    let operand = int32_var(Variable(612_201));
    let signed = old_root(
        Int8,
        &OldMachineTerm::signed_byte(old_word(&operand.clone())),
    );
    for (signed_value, unsigned_value) in BYTE_PAIRS {
        let context = PureFactContext::new().assume_condition_field(
            equal(Int8, signed.clone(), constant(Int8, signed_value)),
            true,
        );
        assert_eq!(
            context.decide_boolean_operand(
                equal(UInt8, operand.clone(), constant(UInt8, unsigned_value)).producer_view()
            ),
            Some(true),
            "int8(u) == {signed_value}"
        );
    }
}
