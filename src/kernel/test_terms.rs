//! Thin test builders that construct `KernelTerm` producers and the program
//! values holding them directly, with no old machine tree. Each builds the
//! same term the corresponding old smart constructor imported to, for
//! operands the old constructor does not fold.

use crate::kernel::{
    Address, AllocationSize, KernelTerm, KernelType, MachineIntegerType, MemoryRange, ProgramValue,
    RangeIndexKind, RetainedInt32, RetainedUInt64, StoredMachineTerm, Variable,
};

/// A test binding declared as `int32 *`, with four-byte elements.
/// A bare address in the kernel carries no such declaration.
pub(crate) fn int32_pointer(address: Address) -> ProgramValue {
    ProgramValue::typed_pointer(address, crate::kernel::ProgramType::Int32.ptr())
}

/// A declared machine integer variable at `format`.
pub(crate) fn machine_variable(format: MachineIntegerType, variable: Variable) -> KernelTerm {
    KernelTerm::variable(KernelType::Program(format.program_type()), variable)
}

/// A written literal of `format` with the given bits (two's complement for a
/// signed format).
pub(crate) fn machine_literal(format: MachineIntegerType, bits: u128) -> KernelTerm {
    KernelTerm::written_machine_literal(format, bits)
}

/// The `int32` program value of an `int32` producer.
pub(crate) fn int32_value(root: KernelTerm) -> ProgramValue {
    ProgramValue::Int32(RetainedInt32::from_exact_root(&root).expect("an int32 producer"))
}

/// The `int32` program value of the literal `bits`.
pub(crate) fn int32_literal_value(bits: u32) -> ProgramValue {
    int32_value(machine_literal(MachineIntegerType::Int32, bits.into()))
}

/// The `int32` program value of the variable `id`.
pub(crate) fn int32_variable_value(id: u64) -> ProgramValue {
    int32_value(machine_variable(MachineIntegerType::Int32, Variable(id)))
}

/// An `int32` literal producer.
pub(crate) fn int32_literal(bits: u32) -> KernelTerm {
    machine_literal(MachineIntegerType::Int32, bits.into())
}

/// An `int32` variable producer.
pub(crate) fn int32_variable(id: u64) -> KernelTerm {
    machine_variable(MachineIntegerType::Int32, Variable(id))
}

/// The stored operand of a machine integer producer, as a kernel API that
/// takes a `StoredMachineTerm` holds it.
pub(crate) fn stored(root: KernelTerm) -> StoredMachineTerm {
    StoredMachineTerm::from_root(root).expect("a machine integer producer")
}

/// The four-byte-element range `base[start..end)` with `int32` bounds, the
/// range `MemoryRange::new` builds.
pub(crate) fn int32_range(base: Address, start: KernelTerm, end: KernelTerm) -> MemoryRange {
    MemoryRange::from_bound_operands(base, stored(start), stored(end), 4, RangeIndexKind::Int32)
}

/// A 32-bit byte count, the size `AllocationSize::int32` builds.
pub(crate) fn int32_allocation_size(bytes: KernelTerm) -> AllocationSize {
    AllocationSize::from_stored(stored(bytes)).expect("an int32 byte count")
}

/// The four-byte-element range `base[start..end)` with literal `int32`
/// bounds.
pub(crate) fn int32_literal_range(base: Address, start: u32, end: u32) -> MemoryRange {
    int32_range(base, int32_literal(start), int32_literal(end))
}

/// A `uint64` program value holding `root`.
pub(crate) fn uint64_value(root: KernelTerm) -> ProgramValue {
    ProgramValue::UInt64(RetainedUInt64::from_exact_root(&root).expect("a uint64 producer"))
}

/// The `uint64` program value of the variable `id`.
pub(crate) fn uint64_variable_value(id: u64) -> ProgramValue {
    uint64_value(machine_variable(MachineIntegerType::UInt64, Variable(id)))
}

/// A `uint64` literal producer.
pub(crate) fn uint64_literal(bits: u64) -> KernelTerm {
    machine_literal(MachineIntegerType::UInt64, bits.into())
}

/// The range `base[start..end)` with `uint64` bounds and `element_width`-byte
/// elements, the range `MemoryRange::new_wide` builds.
pub(crate) fn uint64_range(
    base: Address,
    start: KernelTerm,
    end: KernelTerm,
    element_width: u32,
) -> MemoryRange {
    MemoryRange::from_bound_operands(
        base,
        stored(start),
        stored(end),
        element_width,
        RangeIndexKind::UInt64,
    )
}

/// The `int32` sum `left + right`, retained without folding. Use it only for
/// operands the old smart `add` would not fold: neither a zero, nor two
/// literals, nor a subtraction whose subtrahend is `right`.
pub(crate) fn int32_add(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    KernelTerm::machine_binary_shared(
        MachineIntegerType::Int32,
        crate::kernel::MachineBinaryOp::Add,
        [left, right],
    )
}
