//! The outer constructor of a program type. See design/kernel-types.md.
//! Children still use the compact program encoding. Inspecting one layer
//! never opens a declaration or walks through a child.
mod application;
mod intern;
mod machine;
pub use application::TypeApplication;
pub use machine::{MachineIntegerType, MachineIntegerWidth};
mod datatype;
pub use datatype::{
    AlgebraicFieldObjectClasses, AlgebraicSchemas, AlgebraicType, AlgebraicVariantType,
};
mod names;
pub use names::TypeParameterName;
mod domains;
pub use domains::{KernelType, Sort};

use super::{CallbackSignature, KernelFloatType, ProgramType, SliceElement};

/// A structural view, never a replacement for the original identity.
/// In particular the source spelling of plain char lives on PointerArray.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProgramShape {
    Void,
    Bool,
    MachineInteger(MachineIntegerType),
    Float(KernelFloatType),
    Pointer(ProgramType),
    OpaquePointer,
    Array(ProgramType, u32),
    SlicePointer(SliceElement),
    FunctionPointer(CallbackSignature),
    // This handle can name a rigid parameter or a complete datatype.
    Named(TypeParameterName),
}

impl ProgramType {
    #[inline]
    fn shape(self) -> ProgramShape {
        use ProgramShape as S;
        match self {
            Self::Parameter(name) => S::Named(name),
            Self::ParameterPointer(name) => S::Pointer(Self::Parameter(name)),
            Self::Void => S::Void,
            Self::Bool => S::Bool,
            Self::VoidPointer => S::Pointer(Self::Void),
            Self::VoidPointerPointer => S::Pointer(Self::VoidPointer),
            Self::Pointer => S::OpaquePointer,
            Self::Int8 => S::MachineInteger(MachineIntegerType::Int8),
            Self::Int16 => S::MachineInteger(MachineIntegerType::Int16),
            Self::Int32 => S::MachineInteger(MachineIntegerType::Int32),
            Self::UInt8 => S::MachineInteger(MachineIntegerType::UInt8),
            Self::UInt16 => S::MachineInteger(MachineIntegerType::UInt16),
            Self::UInt32 => S::MachineInteger(MachineIntegerType::UInt32),
            Self::Int64 => S::MachineInteger(MachineIntegerType::Int64),
            Self::UInt64 => S::MachineInteger(MachineIntegerType::UInt64),
            Self::Int128 => S::MachineInteger(MachineIntegerType::Int128),
            Self::UInt128 => S::MachineInteger(MachineIntegerType::UInt128),
            Self::Float32 => S::Float(KernelFloatType::Float32),
            Self::Float64 => S::Float(KernelFloatType::Float64),
            Self::Int8Pointer => S::Pointer(Self::Int8),
            Self::Int16Pointer => S::Pointer(Self::Int16),
            Self::UInt16Pointer => S::Pointer(Self::UInt16),
            Self::Int32Pointer => S::Pointer(Self::Int32),
            Self::UInt8Pointer => S::Pointer(Self::UInt8),
            Self::UInt32Pointer => S::Pointer(Self::UInt32),
            Self::Int64Pointer => S::Pointer(Self::Int64),
            Self::Int128Pointer => S::Pointer(Self::Int128),
            Self::UInt64Pointer => S::Pointer(Self::UInt64),
            Self::UInt128Pointer => S::Pointer(Self::UInt128),
            Self::Float32Pointer => S::Pointer(Self::Float32),
            Self::Float64Pointer => S::Pointer(Self::Float64),
            Self::Int8PointerPointer => S::Pointer(Self::Int8Pointer),
            Self::Int16PointerPointer => S::Pointer(Self::Int16Pointer),
            Self::UInt16PointerPointer => S::Pointer(Self::UInt16Pointer),
            Self::Int32PointerPointer => S::Pointer(Self::Int32Pointer),
            Self::UInt8PointerPointer => S::Pointer(Self::UInt8Pointer),
            Self::UInt32PointerPointer => S::Pointer(Self::UInt32Pointer),
            Self::Int64PointerPointer => S::Pointer(Self::Int64Pointer),
            Self::Int128PointerPointer => S::Pointer(Self::Int128Pointer),
            Self::UInt64PointerPointer => S::Pointer(Self::UInt64Pointer),
            Self::UInt128PointerPointer => S::Pointer(Self::UInt128Pointer),
            Self::Float32PointerPointer => S::Pointer(Self::Float32Pointer),
            Self::Float64PointerPointer => S::Pointer(Self::Float64Pointer),
            Self::FunctionPointer(signature) => S::FunctionPointer(signature),
            Self::Int32Array(n) => S::Array(Self::Int32, n),
            Self::UInt8Array(n) => S::Array(Self::UInt8, n),
            Self::Int8Array(n) => S::Array(Self::Int8, n),
            Self::Int16Array(n) => S::Array(Self::Int16, n),
            Self::UInt16Array(n) => S::Array(Self::UInt16, n),
            Self::UInt32Array(n) => S::Array(Self::UInt32, n),
            Self::Int64Array(n) => S::Array(Self::Int64, n),
            Self::Int128Array(n) => S::Array(Self::Int128, n),
            Self::UInt64Array(n) => S::Array(Self::UInt64, n),
            Self::UInt128Array(n) => S::Array(Self::UInt128, n),
            Self::Float32Array(n) => S::Array(Self::Float32, n),
            Self::Float64Array(n) => S::Array(Self::Float64, n),
            Self::PointerArray(element, n) => S::Array(element.pointer_type(), n),
            Self::SlicePointer(element) => S::SlicePointer(element),
        }
    }

    /// Form a pointer in the current executable subset. In particular,
    /// void * is a declaration type but void is not an addressable value.
    pub fn pointer_to(self) -> Option<Self> {
        use ProgramShape as S;
        Some(match self.shape() {
            S::Named(name) => Self::ParameterPointer(name),
            S::MachineInteger(format) => match format {
                MachineIntegerType::Int8 => Self::Int8Pointer,
                MachineIntegerType::UInt8 => Self::UInt8Pointer,
                MachineIntegerType::Int16 => Self::Int16Pointer,
                MachineIntegerType::UInt16 => Self::UInt16Pointer,
                MachineIntegerType::Int32 => Self::Int32Pointer,
                MachineIntegerType::UInt32 => Self::UInt32Pointer,
                MachineIntegerType::Int64 => Self::Int64Pointer,
                MachineIntegerType::UInt64 => Self::UInt64Pointer,
                MachineIntegerType::Int128 => Self::Int128Pointer,
                MachineIntegerType::UInt128 => Self::UInt128Pointer,
            },
            S::Float(format) => match format {
                KernelFloatType::Float32 => Self::Float32Pointer,
                KernelFloatType::Float64 => Self::Float64Pointer,
            },
            S::Pointer(target) => match target {
                Self::Void => Self::VoidPointerPointer,
                Self::Int8 => Self::Int8PointerPointer,
                Self::UInt8 => Self::UInt8PointerPointer,
                Self::Int16 => Self::Int16PointerPointer,
                Self::UInt16 => Self::UInt16PointerPointer,
                Self::Int32 => Self::Int32PointerPointer,
                Self::UInt32 => Self::UInt32PointerPointer,
                Self::Int64 => Self::Int64PointerPointer,
                Self::UInt64 => Self::UInt64PointerPointer,
                Self::Int128 => Self::Int128PointerPointer,
                Self::UInt128 => Self::UInt128PointerPointer,
                Self::Float32 => Self::Float32PointerPointer,
                Self::Float64 => Self::Float64PointerPointer,
                _ => return None,
            },
            S::Void
            | S::Bool
            | S::OpaquePointer
            | S::Array(..)
            | S::FunctionPointer(_)
            | S::SlicePointer(_) => return None,
        })
    }

    /// The element type and declared length, independent of the byte size.
    pub fn array_elements(self) -> Option<(Self, u32)> {
        match self.shape() {
            ProgramShape::Array(element, n) => Some((element, n)),
            _ => None,
        }
    }

    /// The existing access view skips void and includes pointer-array cells.
    /// It differs from asking whether the outer constructor is a pointer.
    pub fn pointee_type(self) -> Option<Self> {
        match self.shape() {
            ProgramShape::Pointer(Self::Void) => None,
            ProgramShape::Pointer(target) => Some(target),
            ProgramShape::Array(element, _) if matches!(self, Self::PointerArray(..)) => {
                Some(element)
            }
            _ => None,
        }
    }
}

impl MachineIntegerType {
    pub fn from_program_type(program_type: ProgramType) -> Option<Self> {
        match program_type.shape() {
            ProgramShape::MachineInteger(format) => Some(format),
            _ => None,
        }
    }
}

impl KernelFloatType {
    pub fn from_program_type(ty: ProgramType) -> Option<Self> {
        match ty.shape() {
            ProgramShape::Float(format) => Some(format),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::PointerArrayElement;
    use super::*;
    use ProgramShape as S;
    use ProgramType as P;

    #[test]
    fn numeric_types_decompose_one_layer_at_a_time() {
        for (scalar, array) in [
            (P::Int8, P::Int8Array(7)),
            (P::UInt8, P::UInt8Array(7)),
            (P::Int16, P::Int16Array(7)),
            (P::UInt16, P::UInt16Array(7)),
            (P::Int32, P::Int32Array(7)),
            (P::UInt32, P::UInt32Array(7)),
            (P::Int64, P::Int64Array(7)),
            (P::UInt64, P::UInt64Array(7)),
            (P::Int128, P::Int128Array(7)),
            (P::UInt128, P::UInt128Array(7)),
            (P::Float32, P::Float32Array(7)),
            (P::Float64, P::Float64Array(7)),
        ] {
            let integer = MachineIntegerType::from_program_type(scalar);
            let float = KernelFloatType::from_program_type(scalar);
            assert_ne!(integer.is_some(), float.is_some());
            assert_eq!(
                integer
                    .map(MachineIntegerType::program_type)
                    .or_else(|| float.map(KernelFloatType::program_type)),
                Some(scalar)
            );
            let pointer = scalar.pointer_to().unwrap();
            assert_eq!(pointer.pointee_type(), Some(scalar));
            assert_eq!(pointer.pointer_to().unwrap().pointee_type(), Some(pointer));
            assert_eq!(array.array_elements(), Some((scalar, 7)));
            assert_eq!(array.pointee_type(), None);
            for compound in [pointer, array] {
                assert_eq!(MachineIntegerType::from_program_type(compound), None);
                assert_eq!(KernelFloatType::from_program_type(compound), None);
            }
        }
    }

    #[test]
    fn pointer_shape_does_not_grant_a_pointee() {
        let signature = CallbackSignature::UNSPECIFIED;
        assert_eq!(P::VoidPointer.shape(), S::Pointer(P::Void));
        assert_eq!(P::VoidPointerPointer.pointee_type(), Some(P::VoidPointer));
        assert_eq!(P::Pointer.shape(), S::OpaquePointer);
        assert_eq!(
            P::FunctionPointer(signature).shape(),
            S::FunctionPointer(signature)
        );
        let strings = P::SlicePointer(SliceElement::Str);
        assert_ne!(
            strings.shape(),
            P::SlicePointer(SliceElement::UInt8).shape()
        );
        for ty in [
            P::VoidPointer,
            P::Pointer,
            P::FunctionPointer(signature),
            strings,
        ] {
            assert_eq!(ty.pointee_type(), None);
        }
        for unsupported in [
            P::Void,
            P::Bool,
            P::Pointer,
            strings,
            P::Int32Array(2),
            P::Int32PointerPointer,
            P::FunctionPointer(signature),
        ] {
            assert_eq!(unsupported.pointer_to(), None);
        }
        assert_eq!(P::VoidPointer.pointer_to(), Some(P::VoidPointerPointer));
        let name = TypeParameterName::intern("T");
        assert_eq!(
            P::Parameter(name).pointer_to(),
            Some(P::ParameterPointer(name))
        );
        assert_eq!(P::ParameterPointer(name).pointer_to(), None);
        assert_eq!(
            P::ParameterPointer(name).pointee_type(),
            Some(P::Parameter(name))
        );
    }

    #[test]
    fn pointer_arrays_preserve_spelling_and_cell_access() {
        use PointerArrayElement as E;
        for (plain, explicit, cell) in [
            (E::SignedPlainChar, E::Int8, P::Int8Pointer),
            (E::UnsignedPlainChar, E::UInt8, P::UInt8Pointer),
        ] {
            let a = P::PointerArray(plain, 3);
            let b = P::PointerArray(explicit, 3);
            assert_ne!(a, b);
            assert_eq!(a.shape(), b.shape());
            assert_eq!(a.array_elements(), Some((cell, 3)));
            assert_eq!(a.pointee_type(), Some(cell));
            assert!(a.is_pointer());
        }
    }
}
