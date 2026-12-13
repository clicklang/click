//! Retained program values over roots, the values `from_written_word`,
//! `from_test_word` and `crate::kernel::float32` / `float64` build from
//! written words.

use crate::kernel::{
    KernelFloatType, KernelTerm, KernelTermNode, KernelType, MachineIntegerType,
    MachineOperandView, ProgramValue, RetainedInt32, RetainedInt64, RetainedUInt32, RetainedUInt64,
};

macro_rules! retained {
    ($($name:ident => $ty:ident $format:ident;)*) => {$(
        /// The retained value of `root`, observed at its format.
        pub(crate) fn $name(root: KernelTerm) -> $ty {
            $ty::from_exact_root(&root.with_machine_observation_type(MachineIntegerType::$format))
                .expect("a retained machine producer")
        }
    )*};
}

retained! {
    retained_int32 => RetainedInt32 Int32;
    retained_uint32 => RetainedUInt32 UInt32;
    retained_int64 => RetainedInt64 Int64;
    retained_uint64 => RetainedUInt64 UInt64;
}

/// The float value whose bits a machine literal or variable root writes:
/// a literal is the float of those bits, a variable a float variable.
pub(crate) fn float_value(format: KernelFloatType, root: KernelTerm) -> ProgramValue {
    if let Some((_, bits)) = MachineOperandView::Shared(&root).written_literal_bits() {
        return format.retain(format.literal_from_bits(bits as u64));
    }
    let KernelTermNode::Variable(variable) = root.node() else {
        panic!("a literal or variable float word");
    };
    format.retain(KernelTerm::variable(
        KernelType::Program(format.program_type()),
        *variable,
    ))
}

/// A `float` value of a literal or variable word root.
pub(crate) fn float32_value(root: KernelTerm) -> ProgramValue {
    float_value(KernelFloatType::Float32, root)
}

/// A `double` value of a literal or variable word root.
pub(crate) fn float64_value(root: KernelTerm) -> ProgramValue {
    float_value(KernelFloatType::Float64, root)
}

/// The stored operand of `root` observed at `format`, the value
/// `StoredMachineTerm::from_written_word(format, word)` stores.
pub(crate) fn stored_at(
    format: MachineIntegerType,
    root: KernelTerm,
) -> crate::kernel::StoredMachineTerm {
    super::stored(root.with_machine_observation_type(format))
}

/// The shared machine Integer operand of `root` at `format`, the operand
/// `SharedMachineIntegerTerm::intern(format, word)` interns.
pub(crate) fn shared_machine(
    format: MachineIntegerType,
    root: KernelTerm,
) -> crate::kernel::SharedMachineIntegerTerm {
    crate::kernel::SharedMachineIntegerTerm::from_shared(
        format,
        root.with_machine_observation_type(format),
    )
    .expect("a shared machine operand")
}
