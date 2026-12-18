//! Project the checked source vocabulary into kernel declarations. Surface
//! retains spelling, struct tags and the language's reserved names. The
//! kernel owns field slots, recursion, grounding and substitution.
use super::{AlgebraicFieldType, AlgebraicTypeDefinition, generics};
use crate::kernel::{DatatypeDeclaration, DatatypeDeclarations, DatatypeField, FieldForm};

pub(super) fn compile(
    definitions: &[AlgebraicTypeDefinition],
) -> Result<DatatypeDeclarations, String> {
    let mut declarations = Vec::with_capacity(definitions.len());
    for definition in definitions {
        generics::validate_type_parameter_list(
            "algebraic datatype",
            definition.name(),
            definition.type_parameters(),
        )
        .map_err(|error| error.message().to_owned())?;
        let name = definition.name();
        let parameters = definition.type_parameters();
        declarations.push(if definition.struct_value().is_some() {
            // Only the program's struct-value projection introduces a record.
            // Its single constructor lists the fields in declaration order.
            let [constructor] = definition.variants() else {
                return Err(format!(
                    "struct value `{name}` needs exactly one constructor"
                ));
            };
            DatatypeDeclaration::record(name, constructor.fields())
        } else if definition.is_primitive() {
            DatatypeDeclaration::primitive(name, parameters)
        } else {
            DatatypeDeclaration::model(
                name,
                parameters,
                definition
                    .variants()
                    .iter()
                    .map(|variant| (variant.name(), variant.fields()))
                    .collect(),
            )
        });
    }
    DatatypeDeclarations::new(declarations)
}

impl DatatypeField for AlgebraicFieldType {
    fn form(&self) -> FieldForm<'_, Self> {
        match self {
            Self::Integer => FieldForm::Integer,
            Self::Parameter(name) => FieldForm::Parameter(name),
            Self::ParameterPointer(name) => FieldForm::ParameterPointer(name),
            Self::Algebraic { name, arguments } => FieldForm::Application(name, arguments),
            Self::C {
                interface_type,
                object_class,
                ..
            } => FieldForm::Program {
                ty: interface_type.to_kernel_type(),
                required: self.pointer_object_class(),
                declared: object_class.clone(),
            },
        }
    }
}
