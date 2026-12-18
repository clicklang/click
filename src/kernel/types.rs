//! Canonical type identities and domain-specific formation rules.
//! See design/kernel-types.md.
mod application;
mod callback;
mod datatype;
mod declaration;
mod domains;
mod fields;
mod function;
mod ground;
mod intern;
mod machine;
mod names;
mod program;

pub use application::{AlgebraicValueType, TypeApplication};
pub use callback::{CallbackParts, CallbackSignature};
use datatype::AlgebraicFieldObjectClasses;
pub use datatype::{AlgebraicSchemas, AlgebraicType, AlgebraicVariantType};
pub(super) use declaration::clear_instances;
pub use declaration::{DatatypeDeclaration, DatatypeDeclarations, DatatypeField, FieldForm};
pub use domains::{KernelType, PointerDomain, SequenceType, Sort};
pub use fields::{ResourceFieldSchema, ResourceFieldType};
pub use function::{PureFunctionSignature, SpecPureCall};
pub use machine::{MachineIntegerType, MachineIntegerWidth};
pub use names::TypeParameterName;
pub use program::{
    ArrayCell, KernelFloatType, NumericType, Pointee, PointerArrayElement, ProgramType,
    ScalarPointee, SliceElement,
};

#[cfg(test)]
mod tests {
    use super::*;
    use ProgramType as P;

    #[test]
    fn numeric_types_decompose_one_layer_at_a_time() {
        for (scalar, array) in [
            (P::Int8, P::Array(ArrayCell::Int8, 7)),
            (P::UInt8, P::Array(ArrayCell::UInt8, 7)),
            (P::Int16, P::Array(ArrayCell::Int16, 7)),
            (P::UInt16, P::Array(ArrayCell::UInt16, 7)),
            (P::Int32, P::Array(ArrayCell::Int32, 7)),
            (P::UInt32, P::Array(ArrayCell::UInt32, 7)),
            (P::Int64, P::Array(ArrayCell::Int64, 7)),
            (P::UInt64, P::Array(ArrayCell::UInt64, 7)),
            (P::Int128, P::Array(ArrayCell::Int128, 7)),
            (P::UInt128, P::Array(ArrayCell::UInt128, 7)),
            (P::Float32, P::Array(ArrayCell::Float32, 7)),
            (P::Float64, P::Array(ArrayCell::Float64, 7)),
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
            assert_eq!(
                P::Array(ArrayCell::from_program_type(scalar).unwrap(), 7),
                array
            );
            assert_eq!(array.byte_width(), scalar.byte_width() * 7);
            let slice = SliceElement::of_thin_pointer_type(pointer).unwrap();
            assert_eq!(slice.thin_pointer_type(), pointer);
            assert_eq!(pointer.pointer_to().unwrap().pointer_to(), None);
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
        let P::PointerTo(target) = P::VoidPointer else {
            unreachable!()
        };
        assert_eq!(target.program_type(), P::Void);
        assert_eq!(P::VoidPointerPointer.pointee_type(), Some(P::VoidPointer));
        let strings = P::SlicePointer(SliceElement::Str);
        assert_ne!(strings, P::SlicePointer(SliceElement::UInt8));
        for ty in [
            P::VoidPointer,
            P::OpaquePointer,
            P::FunctionPointer(signature),
            strings,
        ] {
            assert_eq!(ty.pointee_type(), None);
        }
        for unsupported in [
            P::Void,
            P::Bool,
            P::OpaquePointer,
            strings,
            P::Array(ArrayCell::Int32, 2),
            P::Int32PointerPointer,
            P::FunctionPointer(signature),
        ] {
            assert_eq!(unsupported.pointer_to(), None);
        }
        assert_eq!(P::VoidPointer.pointer_to(), Some(P::VoidPointerPointer));
        let name = TypeParameterName::intern("T");
        assert_eq!(
            P::Parameter(name).pointer_to(),
            Some(P::PointerTo(Pointee::Parameter(name)))
        );
        assert_eq!(P::PointerTo(Pointee::Parameter(name)).pointer_to(), None);
        assert_eq!(
            P::PointerTo(Pointee::Parameter(name)).pointee_type(),
            Some(P::Parameter(name))
        );
    }

    #[test]
    fn array_formation_preserves_length_and_saturates_layout_only() {
        for cell in [
            ArrayCell::UInt8,
            ArrayCell::Int128,
            ArrayCell::Pointer(PointerArrayElement::Void),
        ] {
            assert_eq!(P::Array(cell, 0).byte_width(), 0);
            let array = P::Array(cell, u32::MAX);
            assert_eq!(
                array.array_elements(),
                Some((cell.program_type(), u32::MAX))
            );
            assert_eq!(array.byte_width(), u32::MAX);
        }
        for ty in [
            P::Bool,
            P::Void,
            P::OpaquePointer,
            P::Int32PointerPointer,
            P::Parameter(TypeParameterName::intern("A")),
            P::SlicePointer(SliceElement::Str),
        ] {
            assert_eq!(ArrayCell::from_program_type(ty), None);
        }
        assert_eq!(SliceElement::Str.thin_pointer_type(), P::UInt8Pointer);
        assert_eq!(
            SliceElement::of_thin_pointer_type(P::UInt8Pointer),
            Some(SliceElement::UInt8)
        );
        assert_eq!(SliceElement::of_thin_pointer_type(P::VoidPointer), None);
    }

    #[test]
    fn pointer_arrays_preserve_spelling_and_cell_access() {
        use PointerArrayElement as E;
        for (plain, explicit, cell) in [
            (E::SignedPlainChar, E::Int8, P::Int8Pointer),
            (E::UnsignedPlainChar, E::UInt8, P::UInt8Pointer),
        ] {
            let a = P::Array(ArrayCell::Pointer(plain), 3);
            let b = P::Array(ArrayCell::Pointer(explicit), 3);
            assert_ne!(a, b);
            assert_eq!(a.array_elements(), b.array_elements());
            assert_eq!(a.array_elements(), Some((cell, 3)));
            assert_eq!(a.pointee_type(), Some(cell));
            assert!(a.is_pointer());
        }
    }
}
