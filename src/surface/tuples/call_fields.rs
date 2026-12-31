//! When a call introduces a symbolic product, each fresh field is named
//! by the same call and its component number. Index the identities when
//! the result enters the path, and retire them with that occurrence.
use super::*;
use crate::kernel::{
    Address, AddressBase, AlgebraicTermNode, AlgebraicValue, ExecutionValue, KernelTerm,
    KernelTermNode, MachineOperandView,
};

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Key {
    Scalar(Variable),
    Pointer(Variable),
    Algebraic(Variable),
}

impl Key {
    fn address(address: &Address) -> Option<Self> {
        let AddressBase::Symbolic(id) = address.base else {
            return None;
        };
        (address == &Address::symbolic(id)).then_some(Self::Pointer(id))
    }

    fn program(value: &ProgramValue) -> Option<Self> {
        match value {
            ProgramValue::Pointer(p) if !p.is_wide() => Self::address(p.address()),
            ProgramValue::Parameter(term) => Self::algebraic(term),
            _ => crate::kernel::single_variable_of_program_value(value).map(Self::Scalar),
        }
    }

    fn algebraic(term: &crate::kernel::AlgebraicTerm) -> Option<Self> {
        match term.node {
            AlgebraicTermNode::Variable(id) => Some(Self::Algebraic(id)),
            _ => None,
        }
    }

    fn retained(term: &KernelTerm) -> Option<Self> {
        if let Some(pointer) = term.old_pointer_value() {
            return Self::program(pointer);
        }
        if let KernelTermNode::Variable(id) = term.node()
            && matches!(term.ty(), crate::kernel::KernelType::Algebraic(_))
        {
            return Some(Self::Algebraic(*id));
        }
        Some(Self::Scalar(*MachineOperandView::Shared(term).variable()?))
    }
}

#[derive(Clone, Default)]
pub(in crate::surface) struct CallFields {
    // Keep distinct occurrences even if another call forwards the tuple.
    fields: PersistentMap<(Key, usize, usize), (usize, ProgramType)>,
}

impl CallFields {
    pub(in crate::surface) fn record(
        &mut self,
        call: usize,
        value: &RetainedProgramValue,
        present: bool,
    ) {
        let ProgramType::Parameter(name) = value.program_type() else {
            return;
        };
        let schema = name.algebraic_type();
        let Some(arity) = arity(schema.name()) else {
            return;
        };
        let mut visit = |index, key: Option<Key>| {
            crate::instrumentation::record_deterministic_work(1);
            let Some(key) = key else {
                return;
            };
            let position = (key, call, index);
            if !present {
                self.fields.remove(&position);
            } else if let Some(ty) = schema.program_field_type(schema.name(), index) {
                self.fields.insert(position, (arity, ty));
            }
        };
        match value.value() {
            ExecutionValue::Native(ProgramValue::Parameter(term)) => {
                if let AlgebraicTermNode::Constructor { fields, .. } = &term.node {
                    for (i, field) in fields.iter().enumerate() {
                        visit(
                            i,
                            match field {
                                AlgebraicValue::Program(value) => Key::program(value),
                                AlgebraicValue::Algebraic(term) => Key::algebraic(term),
                                _ => None,
                            },
                        );
                    }
                }
            }
            ExecutionValue::Shared(root) => {
                if let KernelTermNode::Constructor(product) = root.node() {
                    for (i, field) in product.fields.iter().enumerate() {
                        visit(i, Key::retained(field));
                    }
                }
            }
            _ => {}
        }
    }

    fn get(&self, key: Key) -> Option<(usize, usize, usize, ProgramType)> {
        crate::instrumentation::record_deterministic_work(1);
        let first = (key, 0, 0);
        let (&(held, call, index), &(arity, ty)) = self
            .fields
            .get_key_value(&first)
            .or_else(|| self.fields.get_greater_than(&first))?;
        (held == key).then_some((call, arity, index, ty))
    }
}

impl RecordedStates {
    fn call_field(&self, key: Key) -> Option<(SyntaxTerm, ProgramType)> {
        let (call, arity, index, ty) = self.call_fields.get(key)?;
        let region = self.source_call_region(CodeRegionRef::Region(call));
        Some((
            projection(SyntaxTerm::RegionResult(region), arity, index),
            ty,
        ))
    }

    pub(in crate::surface) fn call_scalar_expression(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<SyntaxTerm> {
        if let Some(region) = self.call_result_naming_integer(term) {
            return Some(SyntaxTerm::RegionResult(region));
        }
        Some(self.call_field(Key::Scalar(*term.variable()?))?.0)
    }

    pub(in crate::surface) fn call_field_type(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<ProgramType> {
        Some(self.call_fields.get(Key::Scalar(*term.variable()?))?.3)
    }

    pub(in crate::surface) fn call_algebraic_field(&self, id: Variable) -> Option<SyntaxTerm> {
        Some(self.call_field(Key::Algebraic(id))?.0)
    }

    pub(in crate::surface) fn call_address_field(
        &self,
        address: &Address,
    ) -> Option<(SyntaxTerm, ProgramType)> {
        self.call_field(Key::address(address)?)
    }

    pub(in crate::surface) fn call_address_base(&self, address: &Address) -> Option<SyntaxTerm> {
        if let Some(region) = self.call_result_naming_pointer(address) {
            return Some(SyntaxTerm::RegionResult(region));
        }
        Some(self.call_address_field(address)?.0)
    }
}
