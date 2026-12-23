//! Result types and the domains over which a proof may bind a variable.
//! Formation depends on the written type alone, never on a proof context.
use super::{KernelFloatType, NumericType};
use crate::kernel::{
    Address, AlgebraicTerm, AlgebraicTermNode, AlgebraicType, MachineIntegerType, Pointer,
    ProgramType, ProgramValue, Variable, effective_type::CAccessClass,
};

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
        match self {
            Self::Bool | Self::Integer | Self::Algebraic(_) => true,
            Self::Program(ty) => ty.is_value(),
            Self::ArrayRef(_) | Self::Sequence(_) => false,
        }
    }

    /// The source has distinct storage and logical Boolean producers.
    /// Passing a truth value to a Bool parameter is the one implicit bridge.
    pub(in crate::kernel) fn accepts_operand(&self, actual: &Self) -> bool {
        self == actual
            || matches!(
                (self, actual),
                (Self::Program(ProgramType::Bool), Self::Bool)
            )
    }

    /// A reference pairs a pointer with its point of observation. The
    /// referenced object may be a whole record or row, even though only
    /// individual cells of that storage can be read as program values.
    pub fn array_reference(element: ProgramType) -> Option<Self> {
        (element.is_value() || element.is_aggregate()).then_some(Self::ArrayRef(element))
    }

    /// A slice paired with its point of observation: its type is that of the
    /// view itself, `slice`, whose elements the point fixes.
    pub(in crate::kernel) fn slice_reference(slice: ProgramType) -> Option<Self> {
        slice
            .ptr()
            .is_slice_pointer()
            .then_some(Self::ArrayRef(slice))
    }

    pub fn array_reference_element(&self) -> Option<ProgramType> {
        match self {
            Self::ArrayRef(ty) => Some(*ty),
            _ => None,
        }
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

impl ProgramType {
    /// Types that admit one symbolic value. Aggregates have storage,
    /// and an unsized target is a value only behind a pointer.
    pub(in crate::kernel) fn is_value(self) -> bool {
        matches!(
            self,
            Self::Bool | Self::Parameter(_) | Self::Number(_) | Self::Pointer(_)
        )
    }

    pub fn is_model_value(self) -> bool {
        self.is_value() && !self.is_function_pointer()
    }

    pub(in crate::kernel) fn symbolic_binding(self, variable: Variable) -> Option<ProgramValue> {
        Some(match self {
            Self::Void => return None,
            Self::Parameter(name) => ProgramValue::Parameter(Box::new(AlgebraicTerm {
                algebraic_type: name.algebraic_type(),
                node: AlgebraicTermNode::Variable(variable),
            })),
            // A Boolean binder carries its own name through its cast (rule C1).
            Self::Bool => ProgramValue::bool_variable(variable),
            Self::Number(NumericType::Integer(format)) => format.symbolic_value(variable),
            Self::Number(NumericType::Float(KernelFloatType::Float32)) => {
                crate::kernel::float32(variable)
            }
            Self::Number(NumericType::Float(KernelFloatType::Float64)) => {
                crate::kernel::float64(variable)
            }
            Self::Pointer(_) => PointerDomain::new(self, None)?.symbolic_value(variable),
            Self::Array(..)
            | Self::Struct(_)
            | Self::Union(_)
            | Self::Str
            | Self::Slice(_)
            | Self::Function(_)
            | Self::Opaque => return None,
        })
    }
}

/// The empty literal can be used at any supported sequence element type.
/// Resolution is local to each use and never mutates an earlier identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SequenceType(Option<ProgramType>);

impl SequenceType {
    pub const EMPTY: Self = Self(None);

    pub fn of(element: ProgramType) -> Option<Self> {
        element.is_model_value().then_some(Self(Some(element)))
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

/// The domain of a pointer binder. Only an object pointer can require
/// an original C object class. Functions have their own address space and
/// a slice binds its count along with its address.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct PointerDomain {
    ty: ProgramType,
    class: Option<CAccessClass>,
}

impl PointerDomain {
    fn new(ty: ProgramType, class: Option<CAccessClass>) -> Option<Self> {
        let admissible = if class.is_some() {
            ty.is_object_pointer()
        } else {
            ty.is_pointer()
        };
        admissible.then_some(Self { ty, class })
    }

    pub fn program_type(&self) -> ProgramType {
        self.ty
    }

    pub fn object_class(&self) -> Option<&CAccessClass> {
        self.class.as_ref()
    }

    pub fn accepts(&self, pointer: &Pointer) -> bool {
        match &self.class {
            Some(class) => {
                pointer.program_type() == self.ty && pointer.supports_object_class(class)
            }
            None => self.ty.accepts_pointer(pointer),
        }
    }

    pub(crate) fn symbolic_address(&self, variable: Variable) -> Address {
        if matches!(
            self.ty,
            ProgramType::Pointer(interned!(ProgramType::Function(_)))
        ) {
            Address::symbolic_function(variable)
        } else {
            Address::symbolic(variable)
        }
    }

    pub fn symbolic_value(&self, variable: Variable) -> ProgramValue {
        let address = self.symbolic_address(variable);
        // A slice binds both components under one name (design/rust-slice-values.md).
        match self.ty {
            ty if ty.is_slice_pointer() => ProgramValue::Pointer(
                Pointer::new(address, ty.slice_data_type())
                    .with_element_count_variable(variable.element_count())
                    .with_type(self.ty),
            ),
            _ => ProgramValue::typed_pointer(address, self.ty)
                .with_pointer_object_class(self.class.clone()),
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
    ProgramInteger(MachineIntegerType),
    Pointer(PointerDomain),
    Algebraic(AlgebraicType),
}

impl Sort {
    /// Common signed index domains. These constants are the same machine
    /// binders a declaration selects at the corresponding format.
    pub const INT32: Self = Self::ProgramInteger(MachineIntegerType::Int32);
    pub const INT64: Self = Self::ProgramInteger(MachineIntegerType::Int64);

    pub fn for_pointer(ty: ProgramType, class: Option<CAccessClass>) -> Option<Self> {
        PointerDomain::new(ty, class).map(Self::Pointer)
    }

    pub fn pointer_type(&self) -> Option<ProgramType> {
        match self {
            Self::Pointer(domain) => Some(domain.program_type()),
            _ => None,
        }
    }

    pub(crate) fn pointer_object_class(&self) -> Option<CAccessClass> {
        match self {
            Self::Pointer(domain) => domain.object_class().cloned(),
            _ => None,
        }
    }

    pub fn symbolic_pointer_value(&self, variable: Variable) -> Option<ProgramValue> {
        match self {
            Self::Pointer(domain) => Some(domain.symbolic_value(variable)),
            _ => None,
        }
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
    pub(crate) fn for_program_field(ty: ProgramType, class: Option<CAccessClass>) -> Option<Self> {
        if class.is_some() {
            return Self::for_pointer(ty, class);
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
        } else {
            Self::for_pointer(ty, None)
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
            Self::Pointer(domain) => KernelType::Program(domain.program_type()),
            Self::ProgramInteger(format) => KernelType::machine_integer(*format),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointer_domains_distinguish_classes_address_spaces_and_slices() {
        use crate::kernel::{CallbackSignature, effective_type::CScalarClass};
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let function = ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr();
        let slice = ProgramType::UInt8.slice().ptr();
        for ty in [function, slice] {
            assert!(Sort::for_pointer(ty, Some(class.clone())).is_none());
            assert!(Sort::for_pointer(ty, None).is_some());
        }
        let variable = Variable(9);
        let Sort::Pointer(callback) = Sort::for_pointer(function, None).unwrap() else {
            unreachable!()
        };
        assert_eq!(
            callback.symbolic_address(variable),
            Address::symbolic_function(variable)
        );
        let ty = ProgramType::Int32.ptr();
        let plain = Sort::for_pointer(ty, None).unwrap();
        let classed = Sort::for_pointer(ty, Some(class)).unwrap();
        assert_ne!(plain, classed);
        assert_eq!(plain.value_type(), classed.value_type());
        let Sort::Pointer(domain) = &classed else {
            unreachable!()
        };
        let ProgramValue::Pointer(pointer) = domain.symbolic_value(variable) else {
            unreachable!()
        };
        assert!(domain.accepts(&pointer));
        let Some(ProgramValue::Pointer(unclassified)) = plain.symbolic_pointer_value(variable)
        else {
            unreachable!()
        };
        assert!(!domain.accepts(&unclassified));
        assert_eq!(
            domain.symbolic_address(variable),
            Address::symbolic(variable)
        );
    }

    #[test]
    fn descriptors_and_non_values_cannot_become_variable_roots() {
        use crate::kernel::{KernelTerm, PureFunctionSignature};
        for ty in [
            KernelType::Program(ProgramType::Void),
            KernelType::Program(ProgramType::Int32.array(2)),
            KernelType::ArrayRef(ProgramType::Int32),
            KernelType::Sequence(SequenceType::EMPTY),
        ] {
            assert!(KernelTerm::try_variable(ty.clone(), Variable(45)).is_none());
            assert!(PureFunctionSignature::new("bad".into(), vec![], ty).is_err());
        }
        assert!(KernelType::array_reference(ProgramType::Int32).is_some());
        assert!(KernelType::array_reference(ProgramType::Void).is_none());
        let node = ProgramType::struct_type("Node");
        for ty in [node, ProgramType::union_type("Node"), node.ptr().array(3)] {
            assert!(!ty.is_value());
            assert_eq!(
                KernelType::array_reference(ty),
                Some(KernelType::ArrayRef(ty))
            );
        }
        assert!(KernelType::array_reference(node.slice()).is_none());
        assert_eq!(
            KernelType::slice_reference(node.slice()),
            Some(KernelType::ArrayRef(node.slice()))
        );
        assert!(KernelType::slice_reference(node).is_none());
    }

    #[test]
    fn only_a_decayed_array_binds_an_address() {
        let slots = ProgramType::Int32.ptr().array(3);
        let addresses = slots.array_element_type().unwrap().ptr();
        assert_eq!(addresses, ProgramType::Int32.ptr().ptr());
        assert!(Sort::for_program_value(slots).is_none());
        let data = ProgramType::Int32.array(3);
        let variable = Variable(8);
        let sort = Sort::for_program_value(addresses).unwrap();
        let value = sort.symbolic_pointer_value(variable).unwrap();
        assert_eq!(value.program_type(), addresses);
        assert_eq!(addresses.symbolic_binding(variable), Some(value));
        assert!(data.symbolic_binding(variable).is_none());
        assert!(ProgramType::Void.symbolic_binding(variable).is_none());
    }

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
        assert_eq!(Sort::for_pointer(ProgramType::Int32, None), None);
        for ty in [
            ProgramType::Float32,
            ProgramType::Void,
            ProgramType::Int32.array(3),
        ] {
            assert_eq!(Sort::for_program_value(ty), None);
        }
        for ty in [
            ProgramType::Int32,
            ProgramType::UInt64,
            ProgramType::Int128,
            ProgramType::Int32.ptr(),
            ProgramType::Str.ptr(),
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
