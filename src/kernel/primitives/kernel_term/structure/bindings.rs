//! The lexical environment is shared by syntax operations, alpha keys and
//! graph templates. A binding changes exactly one name in one carrier. A
//! saved change restores the previous entry even under repeated shadowing.
use super::*;

#[derive(Clone)]
pub(in crate::kernel) struct ScopedNames<T> {
    pub program_values: HashMap<Variable, T>,
    pub integer: HashMap<Variable, T>,
    pub algebraic: HashMap<Variable, T>,
}

impl<T> Default for ScopedNames<T> {
    fn default() -> Self {
        Self {
            program_values: HashMap::new(),
            integer: HashMap::new(),
            algebraic: HashMap::new(),
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::kernel) struct BindingChange<T> {
    carrier: BindingCarrier,
    name: Variable,
    pub previous: Option<T>,
}

impl BindingCarrier {
    pub(in crate::kernel) fn of_sort(sort: &crate::kernel::Sort) -> Self {
        use crate::kernel::Sort;
        match sort {
            Sort::Integer => Self::Integer,
            Sort::Algebraic(_) => Self::Algebraic,
            Sort::Bitvector32 | Sort::ProgramInteger(_) | Sort::Pointer(_) | Sort::Condition => {
                Self::Program
            }
        }
    }
}

impl<T: Copy> ScopedNames<T> {
    pub(in crate::kernel) fn is_empty(&self) -> bool {
        self.program_values.is_empty() && self.integer.is_empty() && self.algebraic.is_empty()
    }

    pub(in crate::kernel) fn get(&self, carrier: BindingCarrier, name: Variable) -> Option<T> {
        match carrier {
            BindingCarrier::Integer => &self.integer,
            BindingCarrier::Program => &self.program_values,
            BindingCarrier::Algebraic => &self.algebraic,
        }
        .get(&name)
        .copied()
    }

    pub(in crate::kernel) fn change(
        &mut self,
        carrier: BindingCarrier,
        name: Variable,
        value: Option<T>,
    ) -> BindingChange<T> {
        let entries = match carrier {
            BindingCarrier::Integer => &mut self.integer,
            BindingCarrier::Program => &mut self.program_values,
            BindingCarrier::Algebraic => &mut self.algebraic,
        };
        let previous = match value {
            Some(value) => entries.insert(name, value),
            None => entries.remove(&name),
        };
        BindingChange {
            carrier,
            name,
            previous,
        }
    }

    pub(in crate::kernel) fn undo(&mut self, change: BindingChange<T>) {
        self.change(change.carrier, change.name, change.previous);
    }

    pub(in crate::kernel) fn restore(&mut self, changes: &[BindingChange<T>]) {
        for change in changes.iter().rev() {
            self.undo(*change);
        }
    }
}
