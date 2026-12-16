use super::*;
use crate::kernel::{KernelFold, KernelFoldIndex, KernelType};

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::surface::proof) enum BinderCarrier {
    Program,
    Integer,
    Algebraic,
}

#[derive(Default)]
struct FoldNames {
    active: bool,
    // Integer and program variables are separate namespaces even at the same ID.
    names: BTreeMap<(BinderCarrier, Variable), SurfaceBinder>,
    // Recover the stride of a displaced match payload and distinguish
    // a slice binder from the data pointer it supplies.
    pointers: BTreeMap<Variable, ProgramType>,
}

thread_local! {
    static FOLD_NAMES: std::cell::RefCell<FoldNames> = Default::default();
}

pub(in crate::surface::proof) fn binder_name(
    integer: bool,
    variable: Variable,
) -> Option<SurfaceBinder> {
    let carrier = if integer {
        BinderCarrier::Integer
    } else {
        BinderCarrier::Program
    };
    scoped_binder_name(carrier, variable)
}

/// The element type of the slice the program binder `variable` names, when
/// it names one.
pub(in crate::surface::proof) fn slice_binder_element(
    variable: Variable,
) -> Option<crate::kernel::SliceElement> {
    match pointer_binder_type(variable)? {
        ProgramType::SlicePointer(element) => Some(element),
        _ => None,
    }
}

pub(super) fn pointer_binder_type(variable: Variable) -> Option<ProgramType> {
    FOLD_NAMES.with(|slot| slot.borrow().pointers.get(&variable).copied())
}

/// Retain the pointer type for the lifetime of the program binder.
pub(in crate::surface::proof) struct PointerBinding {
    variable: Variable,
    previous: Option<ProgramType>,
}
impl PointerBinding {
    pub(in crate::surface::proof) fn enter(variable: Variable, element: ProgramType) -> Self {
        let previous = FOLD_NAMES.with(|slot| slot.borrow_mut().pointers.insert(variable, element));
        Self { variable, previous }
    }
}
impl Drop for PointerBinding {
    fn drop(&mut self) {
        FOLD_NAMES.with(|slot| {
            let mut names = slot.borrow_mut();
            match self.previous.take() {
                Some(previous) => names.pointers.insert(self.variable, previous),
                None => names.pointers.remove(&self.variable),
            };
        });
    }
}

pub(in crate::surface::proof) fn scoped_binder_name(
    carrier: BinderCarrier,
    variable: Variable,
) -> Option<SurfaceBinder> {
    FOLD_NAMES.with(|slot| slot.borrow().names.get(&(carrier, variable)).cloned())
}

/// Whether an enclosing binder of this raise is spelled `name`, so a new
/// binder of that name would shadow it. Bounded by the binder nesting.
pub(in crate::surface::proof) fn written_name_in_scope(name: &str) -> bool {
    FOLD_NAMES.with(|slot| {
        slot.borrow()
            .names
            .values()
            .any(|binder| binder.written() == Some(name))
    })
}

pub(in crate::surface::proof) fn marker() -> SurfaceBinder {
    SurfaceBinder::fresh()
}

/// A binder spelled with the name it was written with, retained on the term
/// that introduces it, when `is_free` says that name shadows nothing its
/// scope names; otherwise a fresh binder.
pub(in crate::surface::proof) fn written_or_fresh(
    written: Option<&str>,
    is_free: impl FnOnce(&str) -> bool,
) -> SurfaceBinder {
    match written {
        Some(name) if is_free(name) => SurfaceBinder::Written(name.to_owned()),
        _ => SurfaceBinder::fresh(),
    }
}

pub(in crate::surface::proof) fn scope(
    f: impl FnOnce() -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let query = Query(FOLD_NAMES.with(|slot| {
        let mut names = slot.borrow_mut();
        let outermost = !names.active;
        names.active = true;
        outermost
    }));
    let _query = query;
    f()
}

struct Query(bool);
impl Drop for Query {
    fn drop(&mut self) {
        if self.0 {
            FOLD_NAMES.with(|slot| *slot.borrow_mut() = FoldNames::default());
        }
    }
}

pub(in crate::surface::proof) struct Binding {
    key: (BinderCarrier, Variable),
    previous: Option<SurfaceBinder>,
}
impl Binding {
    pub(in crate::surface::proof) fn enter(
        key: (BinderCarrier, Variable),
        name: SurfaceBinder,
    ) -> Self {
        let previous = FOLD_NAMES.with(|slot| slot.borrow_mut().names.insert(key, name));
        Self { key, previous }
    }
}
impl Drop for Binding {
    fn drop(&mut self) {
        FOLD_NAMES.with(|slot| {
            let mut names = slot.borrow_mut();
            if let Some(previous) = self.previous.take() {
                names.names.insert(self.key, previous);
            } else {
                names.names.remove(&self.key);
            }
        });
    }
}

pub(in crate::surface::proof) fn raise_fold(
    fold: &KernelFold,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    raise_parts(
        fold.index,
        fold.result_type() == &KernelType::Integer,
        fold.accumulator,
        fold.item,
        [fold.names[0].as_str(), fold.names[1].as_str()],
        fold.arguments.each_ref(),
        |term| raise_kernel_term(term, parameter_binding, state, bound_variables),
        |name| super::written_binder_name_is_free(name, parameter_binding, state, bound_variables),
    )
}

fn raise_parts<T>(
    index: KernelFoldIndex,
    integer_result: bool,
    accumulator_id: Variable,
    item_id: Variable,
    written: [Option<&str>; 2],
    arguments: [&T; 4],
    recurse: impl Fn(&T) -> Option<SyntaxTerm>,
    name_is_free: impl Fn(&str) -> bool,
) -> Option<SyntaxTerm> {
    scope(|| {
        let [start, end, initial, body] = arguments;
        let bound = |term| {
            let expression = recurse(term)?;
            // Keep a computed machine endpoint at the index's type. The
            // range needs its endpoints typed before elaborating the body.
            if let KernelType::Program(ty) = index.ty()
                && crate::surface::parser::has_arithmetic_spine(&expression)
            {
                return synthesize_observation_operand(expression, ty);
            }
            Some(expression)
        };
        let start = bound(start)?;
        let end = bound(end)?;
        let initial = recurse(initial)?;
        let initial = if integer_result {
            integer_typed_expression(initial)
        } else {
            initial
        };
        let accumulator = written_or_fresh(written[0], &name_is_free);
        let item = written_or_fresh(written[1], |name| {
            name_is_free(name) && accumulator.written() != Some(name)
        });
        let body = {
            let _acc = Binding::enter(
                (
                    if integer_result {
                        BinderCarrier::Integer
                    } else {
                        BinderCarrier::Program
                    },
                    accumulator_id,
                ),
                accumulator.clone(),
            );
            let _item = Binding::enter(
                (
                    if index == KernelFoldIndex::Integer {
                        BinderCarrier::Integer
                    } else {
                        BinderCarrier::Program
                    },
                    item_id,
                ),
                item.clone(),
            );
            recurse(body)?
        };
        // An Integer range is typed by its endpoints. Only a range of two
        // literals, which would elaborate at `int32`, binds them at
        // `Integer` first; any other endpoint already fixes the type.
        let literal = |term: &SyntaxTerm| match term {
            SyntaxTerm::IntegerLiteral(_) => true,
            SyntaxTerm::Negate(inner) => matches!(**inner, SyntaxTerm::IntegerLiteral(_)),
            _ => false,
        };
        let (start, end, bounds) = if index == KernelFoldIndex::Integer
            && literal(&start)
            && literal(&end)
        {
            let start_name = marker();
            let end_name = marker();
            (
                start_name.reference(),
                end_name.reference(),
                Some((start_name, start, end_name, end)),
            )
        } else {
            (start, end, None)
        };
        let expression = SyntaxTerm::RangeFold {
            start: Box::new(start),
            end: Box::new(end),
            initial: Box::new(initial),
            accumulator,
            item,
            body: Box::new(body),
        };
        let expression = if let Some((start_name, start, end_name, end)) = bounds {
            SyntaxTerm::Let {
                name: start_name,
                click_type: Some(ClickType::Integer),
                value: Box::new(start),
                body: Box::new(SyntaxTerm::Let {
                    name: end_name,
                    click_type: Some(ClickType::Integer),
                    value: Box::new(end),
                    body: Box::new(expression),
                }),
            }
        } else {
            expression
        };
        Some(expression)
    })
}
