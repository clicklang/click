//! Kernel representations shared by program lowering and Surface elaboration.
use crate::kernel::AlgebraicValueType;
use crate::languages::interface::InterfaceType;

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

/// Report the selected C declaration.
pub fn describe_callback_signature(signature: crate::kernel::CallbackSignature) -> String {
    signature.declaration_spelling()
}

pub fn describe_interface_type(interface_type: InterfaceType) -> String {
    if matches!(interface_type.base_type(), InterfaceType::Char(_)) {
        interface_type.c_spelling().replace(" *", "*")
    } else {
        interface_type.to_kernel_type().declaration_spelling()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{CallbackSignature, ExceptionalSignature, ProgramType};

    #[test]
    fn opaque_identity_uses_the_application_even_when_arguments_print_alike() {
        use crate::kernel::TypeParameterName;
        let instance = |length| {
            let arg = AlgebraicValueType::Program(ProgramType::Int32.array(length));
            let ty = primitive_instance_type("Buffer", std::slice::from_ref(&arg));
            let carrier = TypeParameterName::of(&ty);
            assert_eq!(ty.name(), "Buffer");
            assert_eq!(carrier.name(), format!("Buffer<int32[{length}]>"));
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
            (ProgramType::Int32.ptr(), true),
            &[
                (ProgramType::Float32, false),
                (ProgramType::UInt8.ptr(), true),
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
