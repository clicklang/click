//! Kernel representations shared by program lowering and Surface elaboration.
use crate::kernel::ArrayCell;
use crate::kernel::{AlgebraicValueType, ProgramType};
use crate::languages::{c::target::LongRank, interface::InterfaceType};
use std::collections::BTreeMap;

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
        use crate::kernel::{AlgebraicSchemas, AlgebraicValueType, AlgebraicVariantType};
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
        let nominal = AlgebraicValueType::application(name, arguments);
        std::sync::Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from([(
            nominal.clone(),
            variants,
        )])))
        .resolve(&nominal)
        .expect("a tuple has one constructor with program fields")
    }
}

/// The instances of Click library primitive types the kernel has been
/// given, by their kernel name: each is a rigid kernel type, and this is how
/// its kernel name reads back as the Surface application `Vec<uint32>`.
/// Each name is a function of its parts alone, so one table serves the
/// whole process.
static PRIMITIVE_INSTANCES: std::sync::LazyLock<
    std::sync::RwLock<BTreeMap<String, (String, Vec<AlgebraicValueType>)>>,
> = std::sync::LazyLock::new(Default::default);

/// The kernel type of an instance of a Click library primitive type,
/// `Vec<uint32>`: a rigid type named by `primitive_kernel_type_name`,
/// recorded so the name reads back as its Surface application.
pub fn primitive_instance_type(
    name: &str,
    arguments: &[AlgebraicValueType],
) -> crate::kernel::AlgebraicType {
    let kernel_name = primitive_kernel_type_name(name, arguments);
    let known = PRIMITIVE_INSTANCES
        .read()
        .expect("primitive instance table")
        .contains_key(&kernel_name);
    if !known {
        PRIMITIVE_INSTANCES
            .write()
            .expect("primitive instance table")
            .insert(kernel_name.clone(), (name.to_string(), arguments.to_vec()));
        crate::kernel::TypeParameterName::declare_library_instance(&kernel_name);
    }
    crate::kernel::AlgebraicType::parameter(kernel_name)
}

/// The kernel's name for an instance of a Click library primitive type,
/// `Vec<uint32>`. The kernel reads each instance as a rigid type of its own:
/// it has no constructors to case on and no structure to induct over, and
/// two instances are one type exactly when their arguments are equal.
fn primitive_kernel_type_name(name: &str, arguments: &[AlgebraicValueType]) -> String {
    fn argument_name(argument: &AlgebraicValueType) -> String {
        match argument {
            AlgebraicValueType::Application(app) if !app.arguments().is_empty() => {
                primitive_kernel_type_name(app.name(), app.arguments())
            }
            AlgebraicValueType::Application(app) => app.name().to_owned(),
            AlgebraicValueType::Parameter(name) => format!("[rigid {name}]"),
            AlgebraicValueType::Integer => "Integer".to_string(),
            AlgebraicValueType::Program(interface_type) => {
                describe_interface_type(interface_type_from_program_type(*interface_type))
            }
            AlgebraicValueType::ObjectPointer(interface_type, class) => {
                format!("{interface_type:?} [{class:?}]")
            }
        }
    }
    format!(
        "{name}<{}>",
        arguments
            .iter()
            .map(argument_name)
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// The primitive type and arguments the kernel type `kernel_name` is an
/// instance of, `("Vec", [uint32])`.
pub fn primitive_instance_of(kernel_name: &str) -> Option<(String, Vec<AlgebraicValueType>)> {
    PRIMITIVE_INSTANCES
        .read()
        .expect("primitive instance table")
        .get(kernel_name)
        .cloned()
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
    let Some(parts) = signature.parts() else {
        return "a function pointer of unspecified type".to_string();
    };
    let spell = |(ty, constant)| {
        let spelling = describe_interface_type(interface_type_from_program_type(ty));
        if constant {
            format!("const {spelling}")
        } else {
            spelling
        }
    };
    let result = spell(parts.result);
    let parameters = parts
        .parameters
        .into_iter()
        .map(spell)
        .collect::<Vec<_>>()
        .join(", ");
    let suffix = match parts.exceptional {
        crate::kernel::ExceptionalSignature::None => "",
        crate::kernel::ExceptionalSignature::Int32 => " throwing int32",
        crate::kernel::ExceptionalSignature::Opaque(_) => {
            unreachable!("no opaque callback encoding")
        }
    };
    format!("{result} (*)({parameters}){suffix}")
}

pub fn describe_interface_type(interface_type: InterfaceType) -> String {
    match interface_type {
        InterfaceType::Parameter(name) => name.name().to_string(),
        InterfaceType::ParameterPointer(name) => format!("{}*", name.name()),
        InterfaceType::Int128 => "int128".to_string(),
        InterfaceType::UInt128 => "uint128".to_string(),

        // Click's logical sort (Stage 5); a head's own spelling is its
        // language's.
        InterfaceType::Bool => "Bool".to_string(),
        InterfaceType::Void => "void".to_string(),
        InterfaceType::VoidPointer => "void*".to_string(),
        InterfaceType::VoidPointerPointer => "void**".to_string(),
        InterfaceType::Pointer => "Pointer".to_string(),
        InterfaceType::Int8 => "int8".to_string(),
        InterfaceType::Int16 => "int16".to_string(),
        InterfaceType::Int32 => "int32".to_string(),
        InterfaceType::Char(_) => "char".to_string(),
        InterfaceType::UInt8 => "uint8".to_string(),
        InterfaceType::UInt16 => "uint16".to_string(),
        InterfaceType::UInt32 => "uint32".to_string(),
        InterfaceType::Int64(_) => "int64".to_string(),
        InterfaceType::UInt64(_) => "uint64".to_string(),
        InterfaceType::Float32 => "float".to_string(),
        InterfaceType::Float64 => "double".to_string(),
        InterfaceType::Int8Pointer | InterfaceType::Int8Array(_) => "int8*".to_string(),
        InterfaceType::Int16Pointer | InterfaceType::Int16Array(_) => "int16*".to_string(),
        InterfaceType::UInt16Pointer | InterfaceType::UInt16Array(_) => "uint16*".to_string(),
        InterfaceType::Int32Pointer | InterfaceType::Int32Array(_) => "int32*".to_string(),
        InterfaceType::CharPointer(_) | InterfaceType::CharArray(_, _) => "char*".to_string(),
        InterfaceType::UInt8Pointer | InterfaceType::UInt8Array(_) => "uint8*".to_string(),
        InterfaceType::UInt32Pointer | InterfaceType::UInt32Array(_) => "uint32*".to_string(),
        InterfaceType::Int64Pointer(_) | InterfaceType::Int64Array(_, _) => "int64*".to_string(),
        InterfaceType::Int128Pointer | InterfaceType::Int128Array(_) => "int128*".to_string(),
        InterfaceType::UInt64Pointer(_) | InterfaceType::UInt64Array(_, _) => "uint64*".to_string(),
        InterfaceType::UInt128Pointer | InterfaceType::UInt128Array(_) => "uint128*".to_string(),
        InterfaceType::Float32Pointer | InterfaceType::Float32Array(_) => "float*".to_string(),
        InterfaceType::Float64Pointer | InterfaceType::Float64Array(_) => "double*".to_string(),
        InterfaceType::Int8PointerPointer => "int8**".to_string(),
        InterfaceType::Int16PointerPointer => "int16**".to_string(),
        InterfaceType::UInt16PointerPointer => "uint16**".to_string(),
        InterfaceType::Int32PointerPointer => "int32**".to_string(),
        InterfaceType::CharPointerPointer(_) => "char**".to_string(),
        InterfaceType::UInt8PointerPointer => "uint8**".to_string(),
        InterfaceType::UInt32PointerPointer => "uint32**".to_string(),
        InterfaceType::Int64PointerPointer(_) => "int64**".to_string(),
        InterfaceType::Int128PointerPointer => "int128**".to_string(),
        InterfaceType::UInt64PointerPointer(_) => "uint64**".to_string(),
        InterfaceType::UInt128PointerPointer => "uint128**".to_string(),
        InterfaceType::Float32PointerPointer => "float**".to_string(),
        InterfaceType::Float64PointerPointer => "double**".to_string(),
        InterfaceType::FunctionPointer(signature) => describe_callback_signature(signature),
        InterfaceType::PointerArray(element, _, length) => {
            format!("{}[{length}]", element.decayed_type_spelling())
        }
        InterfaceType::Slice(element) => element.slice_type_spelling().to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{CallbackSignature, ExceptionalSignature};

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
