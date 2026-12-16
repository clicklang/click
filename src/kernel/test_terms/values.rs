//! Retained program values over roots, the values `from_written_word`,
//! `from_test_word` and `crate::kernel::float32` / `float64` build from
//! written words.

use crate::kernel::{
    KernelFloatType, KernelTerm, KernelTermNode, KernelType, MachineIntegerType,
    MachineOperandView, ProgramValue, RetainedInt32, RetainedInt64, RetainedUInt32, RetainedUInt64,
};

/// Keep the float width and the written carrier of its bits distinct.
pub(crate) fn float_literal(
    format: KernelFloatType,
    carrier: MachineIntegerType,
    bits: u128,
) -> KernelTerm {
    format.written_literal(carrier, bits)
}

/// Supply an exact memory input, including a load kind that disagrees with
/// the floating result type. Only a matching kind is a typed float read.
pub(crate) fn float_read_with_kind(
    format: KernelFloatType,
    point: &crate::kernel::ProgramPoint,
    cell: &crate::kernel::Address,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    use crate::kernel::primitives::{WrittenMachineRead, WrittenWordSlot};
    let read = WrittenMachineRead::named(point.clone(), Box::new(cell.clone()), kind);
    WrittenWordSlot::Read(read, Default::default()).into_numeric_operand(format.program_type())
}

/// Keep the supplied integer expression as an opaque floating input.
pub(crate) fn opaque_float_input(format: KernelFloatType, source: &KernelTerm) -> KernelTerm {
    KernelTerm::opaque_float_replacement(format, source).expect("retained float input")
}

/// An integer literal whose bit pattern fits the declared format.
pub(crate) fn machine_literal_value(format: MachineIntegerType, bits: u128) -> ProgramValue {
    let literal = crate::kernel::MachineIntegerConstant::from_bits(format.format(), bits)
        .expect("literal fits its declared format");
    format
        .constant_value(literal)
        .expect("matching literal format")
}

/// A literal in a C Boolean byte, keeping the spelling even for a
/// noncanonical value or a different integer format.
pub(crate) fn bool_literal_value(format: MachineIntegerType, bits: u128) -> ProgramValue {
    let root = KernelTerm::written_machine_literal(format, bits)
        .with_machine_observation_type(MachineIntegerType::UInt8);
    ProgramValue::Bool(crate::kernel::RetainedBool::from_test_root(root))
}

pub(crate) fn bool_byte_read(
    point: &crate::kernel::ProgramPoint,
    cell: &crate::kernel::Address,
) -> ProgramValue {
    let root = KernelTerm::scalar_read_descriptor(
        MachineIntegerType::UInt8,
        point,
        cell,
        crate::kernel::LoadKind::UInt8,
    )
    .unwrap();
    ProgramValue::Bool(crate::kernel::RetainedBool::from_test_root(root))
}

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

/// The unsigned 32-bit program value of a machine producer.
pub(crate) fn uint32_value(root: KernelTerm) -> ProgramValue {
    machine_value(MachineIntegerType::UInt32, root)
}

/// The signed 64-bit program value of a machine producer.
pub(crate) fn int64_value(root: KernelTerm) -> ProgramValue {
    machine_value(MachineIntegerType::Int64, root)
}

/// The program value of a producer observed at `format`.
pub(crate) fn machine_value(format: MachineIntegerType, root: KernelTerm) -> ProgramValue {
    use crate::kernel::{RetainedInt8, RetainedInt16, RetainedInt128, RetainedUInt8};
    use crate::kernel::{RetainedUInt16, RetainedUInt128};
    let root = root.with_machine_observation_type(format);
    let value = match format {
        MachineIntegerType::Int8 => RetainedInt8::from_exact_root(&root).map(ProgramValue::Int8),
        MachineIntegerType::UInt8 => RetainedUInt8::from_exact_root(&root).map(ProgramValue::UInt8),
        MachineIntegerType::Int16 => RetainedInt16::from_exact_root(&root).map(ProgramValue::Int16),
        MachineIntegerType::UInt16 => {
            RetainedUInt16::from_exact_root(&root).map(ProgramValue::UInt16)
        }
        MachineIntegerType::Int32 => RetainedInt32::from_exact_root(&root).map(ProgramValue::Int32),
        MachineIntegerType::UInt32 => {
            RetainedUInt32::from_exact_root(&root).map(ProgramValue::UInt32)
        }
        MachineIntegerType::Int64 => RetainedInt64::from_exact_root(&root).map(ProgramValue::Int64),
        MachineIntegerType::UInt64 => {
            RetainedUInt64::from_exact_root(&root).map(ProgramValue::UInt64)
        }
        MachineIntegerType::Int128 => {
            RetainedInt128::from_exact_root(&root).map(ProgramValue::Int128)
        }
        MachineIntegerType::UInt128 => {
            RetainedUInt128::from_exact_root(&root).map(ProgramValue::UInt128)
        }
    };
    value.unwrap_or_else(|| panic!("a retained {format:?} producer"))
}
