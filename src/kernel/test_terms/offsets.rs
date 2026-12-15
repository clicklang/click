//! Scaled address offsets over typed index operands.

use crate::kernel::{
    AddressOffset, KernelTerm, MachineIntegerType, MachineOperandView, OffsetTree,
    SharedMachineIntegerTerm, Variable,
};

fn index(format: MachineIntegerType, value: KernelTerm) -> SharedMachineIntegerTerm {
    SharedMachineIntegerTerm::from_shared(format, value.with_machine_observation_type(format))
        .expect("a machine index operand")
}

/// A scaled `int32` variable at this byte width.
pub(crate) fn int32_var_offset(variable: Variable, byte_width: i64) -> AddressOffset {
    scaled_int32_root(super::int32_var(variable), byte_width)
}

/// The written `int32` index node, scale kept even when it is a literal.
pub(crate) fn scaled_int32_root(value: KernelTerm, byte_width: i64) -> AddressOffset {
    <AddressOffset as OffsetTree>::int32_scaled(index(MachineIntegerType::Int32, value), byte_width)
}

/// The written 64-bit index node.
pub(crate) fn scaled_int64_root(
    value: KernelTerm,
    byte_width: i64,
    unsigned: bool,
) -> AddressOffset {
    <AddressOffset as OffsetTree>::int64_scaled(
        index(MachineIntegerType::Int64, value),
        byte_width,
        unsigned,
    )
}

/// Apply the same literal folding as pointer arithmetic.
pub(crate) fn scale_int32_root(value: KernelTerm, byte_width: i64) -> AddressOffset {
    crate::kernel::primitives::scaled_index_offset(
        MachineOperandView::Shared(&value),
        byte_width,
        false,
        false,
    )
}

/// Fold literals and recover the exact scale of widened signed indices.
pub(crate) fn scale_int64_root(
    value: KernelTerm,
    byte_width: i64,
    unsigned: bool,
) -> AddressOffset {
    crate::kernel::primitives::scaled_index_offset(
        MachineOperandView::Shared(&value),
        byte_width,
        unsigned,
        true,
    )
}

/// The `uint64` observation of `address`, as a written `(uint64)p` builds it.
pub(crate) fn integer_address_root(address: &crate::kernel::Address) -> KernelTerm {
    KernelTerm::numeric_address_term(
        MachineIntegerType::UInt64,
        address,
        crate::kernel::AddressObjectClass::NONE,
    )
}
