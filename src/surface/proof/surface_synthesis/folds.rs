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
    /// The element type of each program binder in scope that names a slice
    /// (`design/rust-slice-values.md`): its data pointer raises as
    /// `s.as_ptr()`, never as `s`, which is the slice.
    slices: BTreeMap<Variable, crate::kernel::SliceElement>,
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
    FOLD_NAMES.with(|slot| slot.borrow().slices.get(&variable).copied())
}

/// While it lives, the program binder `variable` names a slice of
/// `element`.
pub(in crate::surface::proof) struct SliceBinding {
    variable: Variable,
    previous: Option<crate::kernel::SliceElement>,
}
impl SliceBinding {
    pub(in crate::surface::proof) fn enter(
        variable: Variable,
        element: crate::kernel::SliceElement,
    ) -> Self {
        let previous = FOLD_NAMES.with(|slot| slot.borrow_mut().slices.insert(variable, element));
        Self { variable, previous }
    }
}
impl Drop for SliceBinding {
    fn drop(&mut self) {
        FOLD_NAMES.with(|slot| {
            let mut names = slot.borrow_mut();
            match self.previous.take() {
                Some(previous) => names.slices.insert(self.variable, previous),
                None => names.slices.remove(&self.variable),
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

pub(in crate::surface::proof) fn raise_machine_fold(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let fold = KernelFold::import_machine(term)?;
    raise_fold(&fold, parameter_binding, state, bound_variables)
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
        let (start, end, bounds) = if index == KernelFoldIndex::Integer {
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
