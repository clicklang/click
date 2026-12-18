//! Result types and the domains over which a proof may bind a variable.
//! Formation depends on the written type alone, never on a proof context.
use crate::kernel::{AlgebraicType, MachineIntegerType, ProgramType, ProgramValue, Variable};

/// The type of an expression. A Boolean condition and a stored program
/// Boolean retain different producers. Neither represents a proposition.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum KernelType {
    Bool,
    Integer,
    Program(ProgramType),
    Algebraic(AlgebraicType),
    ArrayRef(ProgramType),
    Sequence(SequenceType),
}

impl KernelType {
    /// Results stored directly on a KernelTerm. An array reference
    /// appears only in an argument slot. Sequences own a separate rope.
    pub(in crate::kernel) fn is_term_result(&self) -> bool {
        !matches!(
            self,
            Self::Program(ProgramType::Void) | Self::ArrayRef(_) | Self::Sequence(_)
        )
    }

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

/// The empty literal can be used at any supported sequence element type.
/// Resolution is local to each use and never mutates an earlier identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SequenceType(Option<ProgramType>);

impl SequenceType {
    pub const EMPTY: Self = Self(None);

    pub fn of(element: ProgramType) -> Option<Self> {
        (!matches!(element, ProgramType::Void | ProgramType::FunctionPointer(_))
            && !element.is_non_pointer_array())
        .then_some(Self(Some(element)))
    }

    pub fn element(self) -> Option<ProgramType> {
        self.0
    }

    /// Joining or comparing sequences can select a previously unknown
    /// element. This compatibility operation does not change equality.
    pub fn common(self, other: Self) -> Option<Self> {
        match (self.0, other.0) {
            (Some(left), Some(right)) if left != right => None,
            (Some(_), _) => Some(self),
            _ => Some(other),
        }
    }

    pub fn accepts(self, element: ProgramType) -> bool {
        Self::of(element)
            .and_then(|other| self.common(other))
            .is_some()
    }
}

/// A quantified domain can carry more information than a result type.
/// In particular a pointer binder may require an original object class.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum Sort {
    Condition,
    Bitvector32,
    Integer,
    ProgramInteger(MachineIntegerType),
    ProgramPointer(ProgramType),
    ProgramObjectPointer(ProgramType, crate::kernel::effective_type::CAccessClass),
    Algebraic(AlgebraicType),
}

impl Sort {
    /// Common signed index domains. These constants are the same machine
    /// binders a declaration selects at the corresponding format.
    pub const INT32: Self = Self::ProgramInteger(MachineIntegerType::Int32);
    pub const INT64: Self = Self::ProgramInteger(MachineIntegerType::Int64);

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

    pub fn machine_integer_type(&self) -> Option<MachineIntegerType> {
        match self {
            Self::ProgramInteger(integer_type) => Some(*integer_type),
            _ => None,
        }
    }

    /// An enum field stores Boolean values in a byte. An abstract program
    /// carrier binds an algebraic value. An object class, when the declaration
    /// supplies one, is part of the binder's domain.
    pub(crate) fn for_program_field(
        ty: ProgramType,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Option<Self> {
        if let Some(class) = class {
            return ty
                .is_pointer()
                .then_some(Self::ProgramObjectPointer(ty, class));
        }
        match ty {
            ProgramType::Bool => Some(Self::ProgramInteger(MachineIntegerType::UInt8)),
            ProgramType::Parameter(name) => Some(Self::Algebraic(name.algebraic_type())),
            _ => Self::for_program_value(ty),
        }
    }

    /// Quantify a program value directly, as for a contract let. Other
    /// roles can call for a different carrier (e.g. a byte for a Bool field).
    pub fn for_program_value(ty: ProgramType) -> Option<Self> {
        if let Some(format) = MachineIntegerType::from_program_type(ty) {
            Some(Self::ProgramInteger(format))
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
            Self::ProgramInteger(format) => KernelType::machine_integer(*format),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binder_domains_keep_their_roles() {
        assert_eq!(Sort::Bitvector32.value_type(), None);
        assert_eq!(
            Sort::for_program_field(ProgramType::Bool, None),
            Some(Sort::ProgramInteger(MachineIntegerType::UInt8))
        );
        let name = crate::kernel::TypeParameterName::intern("field::T");
        assert_eq!(
            Sort::for_program_field(ProgramType::Parameter(name), None),
            Some(Sort::Algebraic(name.algebraic_type()))
        );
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
            ProgramType::Array(crate::kernel::ArrayCell::Int32, 3),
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
