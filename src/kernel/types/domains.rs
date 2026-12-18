//! Result types and the domains over which a proof may bind a variable.
//! Formation depends on the written type alone, never on a proof context.
use crate::kernel::{AlgebraicType, MachineIntegerType, ProgramType, ProgramValue, Variable};

/// The type of an expression. A Boolean condition and a stored program
/// Boolean retain different producers. Neither represents a proposition.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum KernelType {
    Bool,
    Integer,
    Program(ProgramType),
    Algebraic(AlgebraicType),
    ArrayRef(ProgramType),
}

impl KernelType {
    pub fn machine_integer(format: MachineIntegerType) -> Self {
        Self::Program(format.program_type())
    }

    pub fn machine_integer_type(&self) -> Option<MachineIntegerType> {
        match self {
            Self::Program(ty) => MachineIntegerType::from_program_type(*ty),
            _ => None,
        }
    }
}

/// A quantified domain can carry more information than a result type.
/// In particular a pointer binder may require an original object class.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum Sort {
    Condition,
    Bitvector32,
    Integer,
    ProgramInt32,
    ProgramInt64,
    ProgramInteger(MachineIntegerType),
    ProgramPointer(ProgramType),
    ProgramObjectPointer(ProgramType, crate::kernel::effective_type::CAccessClass),
    Algebraic(AlgebraicType),
}

impl Sort {
    pub fn pointer_type(&self) -> Option<ProgramType> {
        match self {
            Self::ProgramPointer(ty) | Self::ProgramObjectPointer(ty, _) => Some(*ty),
            _ => None,
        }
    }

    pub(crate) fn pointer_object_class(
        &self,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        match self {
            Self::ProgramObjectPointer(_, class) => Some(class.clone()),
            _ => None,
        }
    }

    pub fn symbolic_pointer_value(&self, variable: Variable) -> Option<ProgramValue> {
        let ty = self.pointer_type()?;
        // A slice sort's binder names a wide pointer, thin part and count
        // (`design/rust-slice-values.md`, step 2b-iii-b-i).
        if !ty.is_pointer() && !ty.is_slice_pointer() {
            return None;
        }
        Some(
            crate::kernel::symbolic_call_result(ty, variable)
                .with_pointer_object_class(self.pointer_object_class()),
        )
    }

    pub fn machine_integer(integer_type: MachineIntegerType) -> Self {
        match integer_type {
            MachineIntegerType::Int32 => Self::ProgramInt32,
            MachineIntegerType::Int64 => Self::ProgramInt64,
            other => Self::ProgramInteger(other),
        }
    }

    pub fn machine_integer_type(&self) -> Option<MachineIntegerType> {
        match self {
            Self::ProgramInt32 => Some(MachineIntegerType::Int32),
            Self::ProgramInt64 => Some(MachineIntegerType::Int64),
            Self::ProgramInteger(integer_type) => Some(*integer_type),
            _ => None,
        }
    }

    /// Quantify a program value directly, as for a contract let. Other
    /// roles can call for a different carrier (e.g. a byte for a Bool field).
    pub fn for_program_value(ty: ProgramType) -> Option<Self> {
        if let Some(format) = MachineIntegerType::from_program_type(ty) {
            Some(Self::machine_integer(format))
        } else if ty == ProgramType::Bool {
            Some(Self::Condition)
        } else if ty.is_pointer() || ty.is_slice_pointer() {
            Some(Self::ProgramPointer(ty))
        } else {
            None
        }
    }

    /// The expression type of a binder use. This projection alone cannot
    /// witness a classed pointer. The raw bitvector domain has no implicit
    /// numeric interpretation.
    pub fn value_type(&self) -> Option<KernelType> {
        Some(match self {
            Self::Bitvector32 => return None,
            Self::Integer => KernelType::Integer,
            Self::Condition => KernelType::Bool,
            Self::Algebraic(ty) => KernelType::Algebraic(ty.clone()),
            Self::ProgramPointer(ty) | Self::ProgramObjectPointer(ty, _) => {
                if !ty.is_pointer() && !ty.is_slice_pointer() {
                    return None;
                }
                KernelType::Program(*ty)
            }
            Self::ProgramInt32 | Self::ProgramInt64 | Self::ProgramInteger(_) => {
                KernelType::machine_integer(self.machine_integer_type()?)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binder_domains_keep_their_roles() {
        assert_eq!(Sort::Bitvector32.value_type(), None);
        assert_eq!(Sort::Integer.value_type(), Some(KernelType::Integer));
        assert_eq!(
            Sort::for_program_value(ProgramType::Bool),
            Some(Sort::Condition)
        );
        assert_ne!(
            Sort::Condition.value_type(),
            Some(KernelType::Program(ProgramType::Bool))
        );
        assert_eq!(Sort::ProgramPointer(ProgramType::Int32).value_type(), None);
        for ty in [
            ProgramType::Float32,
            ProgramType::Void,
            ProgramType::Int32Array(3),
        ] {
            assert_eq!(Sort::for_program_value(ty), None);
        }
        for ty in [
            ProgramType::Int32,
            ProgramType::UInt64,
            ProgramType::Int128,
            ProgramType::Int32Pointer,
            ProgramType::SlicePointer(crate::kernel::SliceElement::Str),
        ] {
            let domain = Sort::for_program_value(ty).unwrap();
            assert_eq!(domain.value_type(), Some(KernelType::Program(ty)));
            assert_eq!(
                domain.machine_integer_type(),
                KernelType::Program(ty).machine_integer_type()
            );
        }
    }
}
