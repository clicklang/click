//! Scaled address offsets over root indices, the offsets
//! `AddressOffset::scaled_int32_node` and `AddressOffset::scale_int32` (and
//! their 64-bit forms) build from written words.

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

/// The smart `int32` scaled index: a literal index folds into a constant
/// displacement.
pub(crate) fn scale_int32_root(value: KernelTerm, byte_width: i64) -> AddressOffset {
    match MachineOperandView::Shared(&value).written_literal_bits() {
        Some((MachineIntegerType::Int32 | MachineIntegerType::UInt32, bits)) => {
            AddressOffset::constant(i64::from(bits as u32 as i32) * byte_width)
        }
        _ => scaled_int32_root(value, byte_width),
    }
}

/// The smart 64-bit scaled index for an index that is neither a widened
/// `int32` nor a product with one: a literal index folds into a constant
/// displacement.
pub(crate) fn scale_int64_root(
    value: KernelTerm,
    byte_width: i64,
    unsigned: bool,
) -> AddressOffset {
    let constant = match MachineOperandView::Shared(&value).written_literal_bits() {
        Some((MachineIntegerType::UInt64, bits)) if unsigned => i64::try_from(bits as u64)
            .ok()
            .and_then(|value| value.checked_mul(byte_width)),
        Some((MachineIntegerType::Int64, bits)) if !unsigned => {
            (bits as u64 as i64).checked_mul(byte_width)
        }
        _ => None,
    };
    match constant {
        Some(value) => AddressOffset::constant(value),
        None => scaled_int64_root(value, byte_width, unsigned),
    }
}

/// The `uint64` observation of `address`, as a written `(uint64)p` builds it.
pub(crate) fn integer_address_root(address: &crate::kernel::Address) -> KernelTerm {
    KernelTerm::numeric_address_term(
        MachineIntegerType::UInt64,
        address,
        crate::kernel::AddressObjectClass::NONE,
    )
}
