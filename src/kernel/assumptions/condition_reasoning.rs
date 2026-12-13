use super::*;

mod additive_parts;
pub(super) use additive_parts::parts as retained_additive_parts;
mod bounds;
pub(super) use bounds::{OrderFact, retain_order_operand, retained_order_fact};
mod decision;
mod memory_conditions;
mod narrowed_casts;
mod shared_simplification;
pub(in crate::kernel) use narrowed_casts::{narrowed_cast_identity, narrowed_cast_written_carrier};
mod order_paths;
pub(in crate::kernel) use order_paths::cancel_common_offset_addends;
pub(in crate::kernel) use order_paths::signed_uint32_term;
pub(in crate::kernel) use order_paths::unsigned_upper_bound_below_sign_bit;
pub(in crate::kernel) use order_paths::{WIDE_ORDER_FORMATS, order_view_at_format};
pub(in crate::kernel) use order_paths::{
    signed_uint32_operand, unsigned_upper_bound_below_sign_bit_views,
};
mod overflow_intervals;
mod selected_conditions;
mod sign_bit;
mod sign_cast_division;

/// An `int32` literal operand root.
fn int32_word(value: i32) -> KernelTerm {
    KernelTerm::machine_word(MachineIntegerType::Int32, u128::from(value as u32))
}

/// A 64-bit literal operand root with the given bits.
fn literal64(format: MachineIntegerType, bits: u64) -> KernelTerm {
    KernelTerm::machine_word(format, u128::from(bits))
}
