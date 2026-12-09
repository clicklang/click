//! Thin test builders that construct `KernelTerm` producers and the program
//! values holding them directly, with no old machine tree. Each builds the
//! same term the corresponding old smart constructor imported to, for
//! operands the old constructor does not fold.

use crate::kernel::{
    KernelTerm, KernelType, MachineIntegerType, ProgramValue, RetainedInt32, Variable,
};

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
