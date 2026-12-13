//! Typed-root constructors for assumption tests: machine variables and
//! literals, arithmetic, and stored comparisons, built without the old word
//! form.

use crate::kernel::{
    CompareRelation, KernelTerm, KernelType, MachineBinaryOp, MachineIntegerType,
    StoredConditionTerm, Variable,
};

/// A machine variable of `format`.
pub(in crate::kernel) fn var_at(format: MachineIntegerType, variable: Variable) -> KernelTerm {
    KernelTerm::variable(KernelType::Program(format.program_type()), variable)
}

/// An `int32` variable.
pub(in crate::kernel) fn int32_var(variable: Variable) -> KernelTerm {
    var_at(MachineIntegerType::Int32, variable)
}

/// A literal of `format` with these bits.
pub(in crate::kernel) fn literal(format: MachineIntegerType, bits: u128) -> KernelTerm {
    KernelTerm::written_machine_literal(format, bits)
}

/// An `int32` literal with these bits.
pub(in crate::kernel) fn lit32(bits: u32) -> KernelTerm {
    KernelTerm::int32_literal(bits)
}

/// A machine operator over typed roots.
pub(in crate::kernel) fn binary(
    format: MachineIntegerType,
    operator: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_binary_shared(format, operator, [left, right])
}

/// `left + right` at `int32`.
pub(in crate::kernel) fn add32(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    binary(MachineIntegerType::Int32, MachineBinaryOp::Add, left, right)
}

/// A stored comparison of typed roots.
pub(in crate::kernel) fn compare(
    format: MachineIntegerType,
    relation: CompareRelation,
    left: KernelTerm,
    right: KernelTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::from_root(KernelTerm::boolean_comparison(
        format,
        relation,
        [left, right],
    ))
    .expect("stored comparison")
}

/// `left < right` at `int32`.
pub(in crate::kernel) fn signed_less_than(
    left: KernelTerm,
    right: KernelTerm,
) -> StoredConditionTerm {
    compare(
        MachineIntegerType::Int32,
        CompareRelation::LessThan,
        left,
        right,
    )
}

/// `left == right` at `int32`.
pub(in crate::kernel) fn int32_equal(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
    compare(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        left,
        right,
    )
}

/// A stored machine term over a typed root.
pub(in crate::kernel) fn stored(root: KernelTerm) -> crate::kernel::StoredMachineTerm {
    crate::kernel::StoredMachineTerm::from_root(root).expect("stored machine term")
}

/// A `uint64`-indexed memory range of `pointer` over typed bounds, carrying
/// the pointer's origin.
pub(in crate::kernel) fn wide_range(
    pointer: &crate::kernel::Pointer,
    start: u64,
    end: u64,
    element_width: u32,
) -> crate::kernel::MemoryRange {
    crate::kernel::MemoryRange::from_bound_operands(
        pointer.address().clone(),
        stored(literal(MachineIntegerType::UInt64, start.into())),
        stored(literal(MachineIntegerType::UInt64, end.into())),
        element_width,
        crate::kernel::primitives::RangeIndexKind::UInt64,
    )
    .with_pointer_carrier(pointer)
}

/// A typed scalar read of `kind` at `address`, named as the written read is.
pub(in crate::kernel) fn read(
    format: MachineIntegerType,
    point: &crate::kernel::ProgramPoint,
    address: &crate::kernel::Address,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    KernelTerm::scalar_read_descriptor(format, point, address, kind).expect("exact read address")
}
