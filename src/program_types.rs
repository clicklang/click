//! Kernel representations shared by program lowering and Surface elaboration.
use crate::kernel::ArrayCell;
use crate::kernel::{AlgebraicValueType, ProgramType};
use crate::languages::{c::target::LongRank, interface::InterfaceType};

pub mod tuples {
    /// The largest arity the library declares, as Rust implements its standard
    /// traits on tuples of at most twelve components.
    pub const MAX_ARITY: usize = 12;

    pub const PREFIX: &str = "(tuple)";

    /// The datatype, and constructor, name of the tuple type of `arity`
    /// components.
    pub fn type_name(arity: usize) -> String {
        format!("{PREFIX}{arity}")
    }

    /// The kernel type of the tuple of program values of `components`, the
    /// type of a Rust tuple program value (`design/tuples.md`, step T2). It is
    /// the type a specification `(A, B)` of those program types lowers to:
    /// the datatype [`type_name`]`(n)` at the components, whose one
    /// constructor holds them, so a program tuple and a specification tuple
    /// of the same components are one type.
    pub fn program_kernel_type(
        components: &[crate::kernel::ProgramType],
    ) -> crate::kernel::AlgebraicType {
        use crate::kernel::{AlgebraicValueType, AlgebraicVariantType};
        let name = type_name(components.len());
        let arguments = components
            .iter()
            .map(|component| AlgebraicValueType::Program(*component))
            .collect::<Vec<_>>();
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: name.clone(),
            fields: arguments.clone(),
        }]
        .into();
        crate::kernel::AlgebraicType::single(name, arguments, variants)
            .expect("a tuple has one constructor with program fields")
    }
}

/// Retain the typed application so raising never needs a spelling registry.
pub fn primitive_instance_type(
    name: &str,
    arguments: &[AlgebraicValueType],
) -> crate::kernel::AlgebraicType {
    crate::kernel::AlgebraicType::primitive(crate::kernel::TypeApplication::new(
        name.to_owned(),
        arguments.to_vec(),
    ))
}

pub fn interface_type_from_program_type(interface_type: ProgramType) -> InterfaceType {
    match interface_type {
        ProgramType::Parameter(name) => InterfaceType::Parameter(name),
        ProgramType::PointerTo(crate::kernel::Pointee::Parameter(name)) => {
            InterfaceType::ParameterPointer(name)
        }
        ProgramType::Void => InterfaceType::Void,
        ProgramType::Bool => InterfaceType::Bool,
        ProgramType::VoidPointer => InterfaceType::VoidPointer,
        ProgramType::VoidPointerPointer => InterfaceType::VoidPointerPointer,
        ProgramType::OpaquePointer => InterfaceType::Pointer,
        ProgramType::Int8 => InterfaceType::Int8,
        ProgramType::Int16 => InterfaceType::Int16,
        ProgramType::Int32 => InterfaceType::Int32,
        ProgramType::UInt8 => InterfaceType::UInt8,
        ProgramType::UInt16 => InterfaceType::UInt16,
        ProgramType::UInt32 => InterfaceType::UInt32,
        ProgramType::Int64 => InterfaceType::Int64(LongRank::Long),
        ProgramType::UInt64 => InterfaceType::UInt64(LongRank::Long),
        ProgramType::Int128 => InterfaceType::Int128,
        ProgramType::UInt128 => InterfaceType::UInt128,
        ProgramType::Float32 => InterfaceType::Float32,
        ProgramType::Float64 => InterfaceType::Float64,
        ProgramType::Int8Pointer => InterfaceType::Int8Pointer,
        ProgramType::Int16Pointer => InterfaceType::Int16Pointer,
        ProgramType::UInt16Pointer => InterfaceType::UInt16Pointer,
        ProgramType::Int32Pointer => InterfaceType::Int32Pointer,
        ProgramType::UInt8Pointer => InterfaceType::UInt8Pointer,
        ProgramType::UInt32Pointer => InterfaceType::UInt32Pointer,
        ProgramType::Int64Pointer => InterfaceType::Int64Pointer(LongRank::Long),
        ProgramType::Int128Pointer => InterfaceType::Int128Pointer,
        ProgramType::UInt64Pointer => InterfaceType::UInt64Pointer(LongRank::Long),
        ProgramType::UInt128Pointer => InterfaceType::UInt128Pointer,
        ProgramType::Float32Pointer => InterfaceType::Float32Pointer,
        ProgramType::Float64Pointer => InterfaceType::Float64Pointer,
        ProgramType::Int8PointerPointer => InterfaceType::Int8PointerPointer,
        ProgramType::Int16PointerPointer => InterfaceType::Int16PointerPointer,
        ProgramType::UInt16PointerPointer => InterfaceType::UInt16PointerPointer,
        ProgramType::Int32PointerPointer => InterfaceType::Int32PointerPointer,
        ProgramType::UInt8PointerPointer => InterfaceType::UInt8PointerPointer,
        ProgramType::UInt32PointerPointer => InterfaceType::UInt32PointerPointer,
        ProgramType::Int64PointerPointer => InterfaceType::Int64PointerPointer(LongRank::Long),
        ProgramType::Int128PointerPointer => InterfaceType::Int128PointerPointer,
        ProgramType::UInt64PointerPointer => InterfaceType::UInt64PointerPointer(LongRank::Long),
        ProgramType::UInt128PointerPointer => InterfaceType::UInt128PointerPointer,
        ProgramType::Float32PointerPointer => InterfaceType::Float32PointerPointer,
        ProgramType::Float64PointerPointer => InterfaceType::Float64PointerPointer,
        ProgramType::FunctionPointer(signature) => InterfaceType::FunctionPointer(signature),
        ProgramType::Array(ArrayCell::Int8, length) => InterfaceType::Int8Array(length),
        ProgramType::Array(ArrayCell::Int16, length) => InterfaceType::Int16Array(length),
        ProgramType::Array(ArrayCell::UInt16, length) => InterfaceType::UInt16Array(length),
        ProgramType::Array(ArrayCell::Int32, length) => InterfaceType::Int32Array(length),
        ProgramType::Array(ArrayCell::UInt8, length) => InterfaceType::UInt8Array(length),
        ProgramType::Array(ArrayCell::UInt32, length) => InterfaceType::UInt32Array(length),
        ProgramType::Array(ArrayCell::Int64, length) => {
            InterfaceType::Int64Array(LongRank::Long, length)
        }
        ProgramType::Array(ArrayCell::Int128, length) => InterfaceType::Int128Array(length),
        ProgramType::Array(ArrayCell::UInt64, length) => {
            InterfaceType::UInt64Array(LongRank::Long, length)
        }
        ProgramType::Array(ArrayCell::UInt128, length) => InterfaceType::UInt128Array(length),
        ProgramType::Array(ArrayCell::Float32, length) => InterfaceType::Float32Array(length),
        ProgramType::Array(ArrayCell::Float64, length) => InterfaceType::Float64Array(length),
        ProgramType::Array(ArrayCell::Pointer(element), length) => {
            InterfaceType::PointerArray(element, LongRank::Long, length)
        }
        ProgramType::SlicePointer(element) => InterfaceType::Slice(element),
    }
}

/// Report the selected C declaration. Only the kernel decodes the
/// signature's compact representation.
pub fn describe_callback_signature(signature: crate::kernel::CallbackSignature) -> String {
    signature.declaration_spelling()
}

pub fn describe_interface_type(interface_type: InterfaceType) -> String {
    // The source knows whether a byte was written as plain char.
    match interface_type {
        InterfaceType::Char(_) => "char".into(),
        InterfaceType::CharPointer(_) | InterfaceType::CharArray(_, _) => "char*".into(),
        InterfaceType::CharPointerPointer(_) => "char**".into(),
        _ => interface_type.to_kernel_type().declaration_spelling(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{CallbackSignature, ExceptionalSignature};

    #[test]
    fn opaque_identity_uses_the_application_even_when_arguments_print_alike() {
        use crate::kernel::TypeParameterName;
        let instance = |length| {
            let arg = AlgebraicValueType::Program(ProgramType::Array(ArrayCell::Int32, length));
            let ty = primitive_instance_type("Buffer", std::slice::from_ref(&arg));
            let carrier = TypeParameterName::of(&ty);
            assert_eq!(ty.name(), "Buffer");
            assert_eq!(carrier.name(), "Buffer<int32*>");
            assert_eq!(carrier.algebraic_type(), ty);
            assert_eq!(carrier.primitive_instance().unwrap().arguments(), [arg]);
            carrier
        };
        assert_ne!(instance(1), instance(2));
        assert_eq!(instance(1), instance(1));
    }

    #[test]
    fn callback_diagnostics_use_qualified_c_spellings() {
        let signature = CallbackSignature::new(
            (ProgramType::Int32Pointer, true),
            &[
                (ProgramType::Float32, false),
                (ProgramType::UInt8Pointer, true),
                (ProgramType::Bool, false),
            ],
            ExceptionalSignature::Int32,
        )
        .unwrap();
        assert_eq!(
            describe_callback_signature(signature),
            "const int32* (*)(float, const uint8*, Bool) throwing int32"
        );
        assert_eq!(
            describe_callback_signature(CallbackSignature::UNSPECIFIED),
            "a function pointer of unspecified type"
        );
    }
}
