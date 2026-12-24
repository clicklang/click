//! The sizes a program's compiler gave its datatype values.
//!
//! A layout belongs to one program: a crate enum's follows its declaration
//! and attributes. It is no part of a type's identity, since a specification
//! writes the same type without knowing it.
use crate::kernel::AlgebraicType;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

/// The widest datatype cell a program has. Per-byte indexes do this much
/// work for one access. A larger value's size stays `sizeof`.
pub const MAX_VALUE_CELL_BYTES: u32 = 64;

/// A datatype's size and alignment in bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ValueLayout {
    pub size: u32,
    pub alignment: u32,
}

#[derive(Debug, Default)]
struct Table {
    layouts: HashMap<AlgebraicType, ValueLayout>,
    widest: u32,
}

/// The layouts of one program's datatypes.
#[derive(Clone, Debug, Default)]
pub struct ValueLayouts(Arc<Table>);

thread_local! {
    static CURRENT: RefCell<ValueLayouts> = RefCell::default();
}

impl ValueLayouts {
    /// Collects the layouts a compiler reported. Zero-sized values and those
    /// above [`MAX_VALUE_CELL_BYTES`] are left to `sizeof`.
    pub fn new(
        layouts: impl IntoIterator<Item = (AlgebraicType, ValueLayout)>,
    ) -> Result<Self, String> {
        let mut table = Table::default();
        for (ty, layout) in layouts {
            if !layout.alignment.is_power_of_two() || !layout.size.is_multiple_of(layout.alignment)
            {
                return Err(format!("invalid layout of `{}`", ty.name()));
            }
            if !(1..=MAX_VALUE_CELL_BYTES).contains(&layout.size) {
                continue;
            }
            table.widest = table.widest.max(layout.size);
            if let Some(other) = table.layouts.insert(ty.clone(), layout)
                && other != layout
            {
                return Err(format!("conflicting layouts of `{}`", ty.name()));
            }
        }
        Ok(Self(Arc::new(table)))
    }

    /// Those of the program this thread is verifying.
    pub fn current() -> Self {
        CURRENT.with(|current| current.borrow().clone())
    }

    /// Makes these the thread's layouts until the scope is dropped.
    #[must_use]
    pub fn enter(self) -> ValueLayoutScope {
        ValueLayoutScope(CURRENT.replace(self))
    }

    pub(in crate::kernel) fn install(self) {
        CURRENT.set(self);
    }
}

/// Restores the previous program's layouts when dropped.
pub struct ValueLayoutScope(ValueLayouts);

impl Drop for ValueLayoutScope {
    fn drop(&mut self) {
        CURRENT.set(std::mem::take(&mut self.0));
    }
}

pub(super) fn layout_of(ty: &AlgebraicType) -> Option<ValueLayout> {
    CURRENT.with(|current| {
        let current = current.borrow();
        if current.0.layouts.is_empty() {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        current.0.layouts.get(ty).copied()
    })
}

pub(in crate::kernel) fn widest_value_cell() -> u32 {
    CURRENT.with(|current| current.borrow().0.widest)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{TypeApplication, TypeParameterName};

    fn ty(name: &str) -> AlgebraicType {
        AlgebraicType::primitive(TypeApplication::new(name.into(), vec![]))
    }

    #[test]
    fn a_layout_lasts_for_its_program() {
        let value = TypeParameterName::of(&ty("layouts::Scoped"));
        let layout = |size, alignment| ValueLayout { size, alignment };
        let of = |size, alignment| {
            ValueLayouts::new([(ty("layouts::Scoped"), layout(size, alignment))]).unwrap()
        };
        assert!(value.has_abstract_size());
        {
            let _outer = of(24, 8).enter();
            assert_eq!((value.cell_width(), value.cell_alignment()), (24, 8));
            assert_eq!(widest_value_cell(), 24);
            {
                let _inner = of(2, 1).enter();
                assert_eq!((value.cell_width(), value.cell_alignment()), (2, 1));
            }
            assert_eq!(value.cell_width(), 24);
        }
        assert!(value.has_abstract_size());
        // Zero-sized and very large values keep a symbolic size.
        for size in [0, MAX_VALUE_CELL_BYTES + 8] {
            let _scope = of(size, 8).enter();
            assert!(value.has_abstract_size());
        }
        assert!(ValueLayouts::new([(ty("a"), layout(3, 2))]).is_err());
        assert!(ValueLayouts::new([(ty("a"), layout(2, 1)), (ty("a"), layout(4, 1))]).is_err());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/types/value_layouts.rs");
}
