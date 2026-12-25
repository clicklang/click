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
mod quotation;
mod value_layouts;
pub(in crate::kernel) use quotation::{TypeHead, TypeLayer};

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
pub use program::{KernelFloatType, NumericType, ProgramType};
pub(in crate::kernel) use value_layouts::widest_value_cell;
pub use value_layouts::{MAX_VALUE_CELL_BYTES, ValueLayout, ValueLayoutScope, ValueLayouts};

#[cfg(test)]
mod tests {
    use super::*;
    use ProgramType as P;

    #[test]
    fn numeric_types_decompose_one_layer_at_a_time() {
        for scalar in [
            P::Int8,
            P::UInt8,
            P::Int16,
            P::UInt16,
            P::Int32,
            P::UInt32,
            P::Int64,
            P::UInt64,
            P::Int128,
            P::UInt128,
            P::Float32,
            P::Float64,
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
            let pointer = scalar.ptr();
            let array = scalar.array(7);
            assert_eq!(pointer.pointee_type(), Some(scalar));
            assert_eq!(pointer.ptr().pointee_type(), Some(pointer));
            assert_eq!(pointer.ptr().ptr().pointee(), Some(pointer.ptr()));
            assert_eq!(array.array_parts(), Some((scalar, 7)));
            assert_eq!(array.byte_width(), scalar.byte_width() * 7);
            let slice = scalar.slice().ptr();
            assert_eq!(slice.slice_data_type(), pointer);
            assert_eq!(pointer.widened(), Some(slice));
            assert_eq!(array.pointee_type(), None);
            for compound in [pointer, array, slice] {
                assert_eq!(MachineIntegerType::from_program_type(compound), None);
                assert_eq!(KernelFloatType::from_program_type(compound), None);
            }
        }
    }

    #[test]
    fn pointer_formation_does_not_grant_an_object_access() {
        let function = P::Function(CallbackSignature::UNSPECIFIED);
        for target in [P::Void, P::Opaque, function, P::Str, P::UInt8.slice()] {
            assert_eq!(target.ptr().pointee(), Some(target));
            assert_eq!(target.ptr().pointee_type(), None);
            assert_eq!(target.ptr().ptr().pointee_type(), Some(target.ptr()));
        }
        let param = P::Parameter(TypeParameterName::intern("T"));
        assert_eq!(param.ptr().pointee_type(), Some(param));
        assert_ne!(P::Str.ptr(), P::UInt8.slice().ptr());
        assert_eq!(P::Str.ptr().slice_data_type(), P::UInt8.ptr());
        assert_eq!(P::Void.ptr().widened(), None);
    }

    #[test]
    fn array_formation_preserves_length_even_when_the_layout_overflows() {
        for cell in [P::UInt8, P::Int128, P::Void.ptr(), P::Str.ptr(), P::Bool] {
            assert_eq!(cell.array(0).checked_byte_width(), Some(0));
            let array = cell.array(u32::MAX);
            assert_eq!(array.array_parts(), Some((cell, u32::MAX)));
            assert_eq!(
                array.checked_byte_width(),
                cell.byte_width().checked_mul(u32::MAX)
            );
            assert!(!array.is_pointer());
            assert_eq!(array.subscript_type(), Some(cell));
        }
    }
}
