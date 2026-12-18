//! Resource declarations select a restricted domain of expression types.
use super::{AlgebraicType, AlgebraicValueType, KernelType, ProgramType};
use crate::kernel::{AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, IntegerTerm, Variable};
use std::collections::BTreeSet;

/// A resource field has a logical type, never a C storage location.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ResourceFieldType {
    Integer,
    Program(ProgramType),
    Algebraic(AlgebraicType),
}

impl ResourceFieldType {
    /// This role has no condition, array reference or sequence alternative.
    /// A stored Boolean is a program field.
    pub fn value_type(&self) -> KernelType {
        match self {
            Self::Integer => KernelType::Integer,
            Self::Program(ty) => KernelType::Program(*ty),
            Self::Algebraic(ty) => KernelType::Algebraic(ty.clone()),
        }
    }

    fn admitted(&self) -> bool {
        match self {
            Self::Integer => true,
            Self::Program(ty) => ty.is_model_value(),
            Self::Algebraic(ty) => ty.has_consistent_root_schema(),
        }
    }

    pub(in crate::kernel) fn constructor_field(&self) -> AlgebraicValueType {
        match self {
            Self::Integer => AlgebraicValueType::Integer,
            Self::Program(ty) => AlgebraicValueType::Program(*ty),
            Self::Algebraic(ty) => ty.value_type(),
        }
    }

    /// An arbitrary field of a checked schema. Its identity is supplied by
    /// the caller, who also owns the origin and scope of the variable.
    fn symbolic_value(&self, variable: Variable) -> AlgebraicValue {
        match self {
            Self::Integer => AlgebraicValue::Integer(IntegerTerm::Variable(variable)),
            Self::Program(ty) => {
                AlgebraicValue::Program(ty.symbolic_binding(variable).expect("checked model field"))
            }
            Self::Algebraic(ty) => AlgebraicValue::Algebraic(AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Variable(variable),
            }),
        }
    }
}

/// Checked declaration metadata. This does not create an owned instance or
/// authorize a memory access; `ResourceInstance` carries identity and state.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct ResourceFieldSchema {
    fields: std::sync::Arc<[(String, ResourceFieldType)]>,
}

impl ResourceFieldSchema {
    pub fn new(fields: Vec<(String, ResourceFieldType)>) -> Option<Self> {
        let mut names = BTreeSet::new();
        for (name, ty) in &fields {
            if name.is_empty() || !names.insert(name) {
                return None;
            }
            if !ty.admitted() {
                return None;
            }
        }
        Some(Self {
            fields: fields.into(),
        })
    }

    pub fn fields(&self) -> &[(String, ResourceFieldType)] {
        &self.fields
    }

    /// The caller supplies fresh variables in declaration order and owns
    /// the resulting origin records. Stop on the first allocation refusal.
    pub fn symbolic_fields<E>(
        &self,
        mut next: impl FnMut() -> Result<Variable, E>,
    ) -> Result<Vec<AlgebraicValue>, E> {
        let mut values = Vec::with_capacity(self.fields.len());
        for (_, field) in self.fields() {
            values.push(field.symbolic_value(next()?));
        }
        Ok(values)
    }

    pub fn is_fieldless(&self) -> bool {
        self.fields.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        ArrayCell, CallbackSignature, PointerArrayElement, ResourceFieldValues, SequenceType,
    };

    #[test]
    fn a_model_field_and_sequence_admit_the_same_data_carriers() {
        for ty in [
            ProgramType::Void,
            ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED),
            ProgramType::Array(ArrayCell::Int32, 4),
        ] {
            assert!(SequenceType::of(ty).is_none());
            assert!(
                ResourceFieldSchema::new(vec![("v".into(), ResourceFieldType::Program(ty))])
                    .is_none()
            );
        }
        let pointers = ProgramType::Array(ArrayCell::Pointer(PointerArrayElement::UInt8), 4);
        assert!(SequenceType::of(pointers).is_some());
        let schema = ResourceFieldSchema::new(vec![
            ("p".into(), ResourceFieldType::Program(pointers)),
            ("n".into(), ResourceFieldType::Integer),
            ("b".into(), ResourceFieldType::Program(ProgramType::Bool)),
        ])
        .unwrap();
        let mut supplied = (0..3).map(Variable);
        let values = schema
            .symbolic_fields(|| supplied.next().ok_or(()))
            .unwrap();
        assert!(ResourceFieldValues::from(values).matches_schema(&schema));
        let mut calls = 0;
        let result = schema.symbolic_fields(|| {
            calls += 1;
            if calls == 2 {
                Err("exhausted")
            } else {
                Ok(Variable(calls))
            }
        });
        assert_eq!(result, Err("exhausted"));
        assert_eq!(calls, 2);
    }
}
