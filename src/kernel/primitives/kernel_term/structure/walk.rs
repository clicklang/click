//! Iterative postorder over the expression DAG. A distinct visit is scoped.
//! Occurrence queries intentionally walk repeated slots. Intrinsic summaries
//! can instead discharge the declarations on each edge at the parent.
use super::*;
use crate::id_hash::{FingerprintHasher, U64Map};
use std::hash::BuildHasherDefault;

#[derive(Debug, PartialEq, Eq)]
pub(in crate::kernel) enum WalkError {
    Work,
    Opaque,
    Invalid,
}

pub(in crate::kernel) type WalkResult<T> = Result<T, WalkError>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::kernel) enum Visits {
    Scoped,
    Occurrences,
    Intrinsic,
}

/// Finish a subtree without inspecting its children, stop the entire
/// operation (e.g. a membership query), or ask for its immediate inputs.
pub(in crate::kernel) enum Step<T> {
    Done(T),
    Break(T),
    Descend,
}

pub(in crate::kernel) trait Operation {
    type Value: Clone;
    fn visits(&self) -> Visits {
        Visits::Scoped
    }
    /// Intrinsic results can be shared across related roots of one query.
    /// The caller owns the table and the walker fills it only on completion.
    /// A scoped walk always uses its own table keyed by lexical frame.
    fn intrinsic_cache(&mut self) -> Option<&mut U64Map<Self::Value>> {
        None
    }
    fn checkpoint(&mut self, units: usize) -> WalkResult<()> {
        if crate::instrumentation::deadline_exceeded_with_work(units) {
            Err(WalkError::Work)
        } else {
            Ok(())
        }
    }
    /// A consumer with additional scope-sensitive state (registered load
    /// keys, for example) can mirror each edge. A successful push always
    /// gets a pop, including on interruption or an early answer.
    fn push_scope(&mut self, _: &[Declaration]) -> WalkResult<()> {
        Ok(())
    }
    fn pop_scope(&mut self) {}
    fn enter(&mut self, term: &KernelTerm, scope: &BindingStack) -> WalkResult<Step<Self::Value>>;
    /// Supply a result for a selected operand whose parameter imposes
    /// an additional policy. Most slots use the child's ordinary reading.
    fn input(&mut self, _: &KernelTerm, _: Slot<'_>) -> WalkResult<Option<Self::Value>> {
        Ok(None)
    }
    fn finish(
        &mut self,
        term: &KernelTerm,
        scope: &BindingStack,
        inputs: Vec<Self::Value>,
    ) -> WalkResult<Self::Value>;
}

enum Task<'a> {
    Enter(&'a KernelTerm),
    Next(&'a KernelTerm, Layer<'a>, usize, usize),
    Leave,
}

impl KernelTerm {
    pub(in crate::kernel) fn fold_scoped<T: Clone>(
        &self,
        operation: &mut dyn Operation<Value = T>,
    ) -> WalkResult<T> {
        let mut scopes = Vec::new();
        let result = self.fold_in_scopes(operation, &mut scopes);
        for _ in scopes.into_iter().rev() {
            operation.pop_scope();
        }
        result
    }

    fn fold_in_scopes<T: Clone>(
        &self,
        operation: &mut dyn Operation<Value = T>,
        scopes: &mut Vec<usize>,
    ) -> WalkResult<T> {
        let visits = operation.visits();
        let mut stack = BindingStack::default();
        // Keep the current action out of the stack. An immediate answer
        // (including an owner cache hit) needs no work lists or local table.
        let mut current = Some(Task::Enter(self));
        let mut pending = Vec::new();
        let mut results = Vec::new();
        let mut intrinsic = U64Map::default();
        // Both components are internal ids. Compare the complete pair even
        // when two keys have the same fingerprint.
        let mut scoped = HashMap::<_, T, BuildHasherDefault<FingerprintHasher>>::default();
        operation.checkpoint(1)?;
        while let Some(task) = current.take().or_else(|| pending.pop()) {
            let (root, value) = match task {
                Task::Enter(term) => {
                    let previous = match visits {
                        Visits::Occurrences => None,
                        Visits::Scoped => scoped.get(&(term.id(), stack.frame())),
                        Visits::Intrinsic => operation
                            .intrinsic_cache()
                            .unwrap_or(&mut intrinsic)
                            .get(&term.id()),
                    };
                    if let Some(previous) = previous {
                        if pending.is_empty() {
                            return Ok(previous.clone());
                        }
                        results.push(previous.clone());
                        continue;
                    }
                    match operation.enter(term, &stack)? {
                        Step::Break(result) => return Ok(result),
                        Step::Done(value) => (term, value),
                        Step::Descend => {
                            let layer = term.node().layer();
                            if matches!(layer.head, Head::Input(_)) {
                                return Err(WalkError::Opaque);
                            }
                            current = Some(Task::Next(term, layer, results.len(), 0));
                            continue;
                        }
                    }
                }
                Task::Next(term, layer, base, index) => {
                    // Schedule just one edge. A very wide call can stop at
                    // its first argument without enqueuing the remaining ones.
                    if let Some(slot) = layer.slot(index) {
                        // Charge the edge before invoking a payload adapter or
                        // allocating and resolving any declarations on it.
                        operation.checkpoint(1)?;
                        pending.push(Task::Next(term, layer, base, index + 1));
                        if visits != Visits::Intrinsic
                            && let Some(bindings) = slot.bindings
                        {
                            operation.checkpoint(bindings.len())?;
                            let declarations = bindings.declarations().ok_or(WalkError::Opaque)?;
                            operation.push_scope(&declarations)?;
                            scopes.push(declarations.len());
                            stack.enter(declarations);
                            pending.push(Task::Leave);
                        } else if let Some(value) = operation.input(term, slot)? {
                            results.push(value);
                            continue;
                        }
                        current = Some(Task::Enter(slot.value));
                        continue;
                    }
                    let inputs = if pending.is_empty() {
                        std::mem::take(&mut results)
                    } else {
                        results.split_off(base)
                    };
                    (term, operation.finish(term, &stack, inputs)?)
                }
                Task::Leave => {
                    stack.leave(scopes.pop().expect("entered scope"));
                    operation.pop_scope();
                    continue;
                }
            };
            // Only an owner cache can be queried again after the last
            // result. Avoid copying the root into a table about to be dropped.
            let last = pending.is_empty();
            match visits {
                Visits::Scoped if !last => {
                    scoped.insert((root.id(), stack.frame()), value.clone());
                }
                Visits::Intrinsic => {
                    if let Some(cache) = operation.intrinsic_cache() {
                        cache.insert(root.id(), value.clone());
                    } else if !last {
                        intrinsic.insert(root.id(), value.clone());
                    }
                }
                _ => {}
            }
            if last {
                return Ok(value);
            }
            results.push(value);
        }
        unreachable!("a walk returns its final result")
    }

    pub(in crate::kernel) fn visit_slots(
        &self,
        visits: Visits,
        mut visit: impl FnMut(&KernelTerm, &BindingStack) -> WalkResult<Step<()>>,
    ) -> WalkResult<()> {
        struct Visit<'a> {
            visits: Visits,
            visit: &'a mut dyn FnMut(&KernelTerm, &BindingStack) -> WalkResult<Step<()>>,
        }
        impl Operation for Visit<'_> {
            type Value = ();
            fn visits(&self) -> Visits {
                self.visits
            }
            // Dependency readers may also run outside a checked operation.
            // Inside a checked collection every record is a checkpoint and
            // latches exhaustion for the caller before we unwind.
            fn checkpoint(&mut self, units: usize) -> WalkResult<()> {
                #[cfg(any(test, feature = "test-support"))]
                crate::instrumentation::record_checked_collection_attempt();
                crate::instrumentation::record_deterministic_work(units);
                if crate::instrumentation::checked_collection_exhausted() {
                    Err(WalkError::Work)
                } else {
                    Ok(())
                }
            }
            fn enter(&mut self, term: &KernelTerm, scope: &BindingStack) -> WalkResult<Step<()>> {
                (self.visit)(term, scope)
            }
            fn finish(&mut self, _: &KernelTerm, _: &BindingStack, _: Vec<()>) -> WalkResult<()> {
                Ok(())
            }
        }
        self.fold_scoped(&mut Visit {
            visits,
            visit: &mut visit,
        })
    }

    /// Replacements are terminal, so a simultaneous substitution never
    /// rewrites its replacements. The owner freshens conflicting declarations.
    pub(in crate::kernel) fn transform(
        &self,
        mut replace: impl FnMut(&KernelTerm, &BindingStack) -> WalkResult<Option<KernelTerm>>,
    ) -> WalkResult<KernelTerm> {
        type Replacement<'a> =
            dyn FnMut(&KernelTerm, &BindingStack) -> WalkResult<Option<KernelTerm>> + 'a;
        struct Transform<'a>(&'a mut Replacement<'a>);
        impl Operation for Transform<'_> {
            type Value = KernelTerm;
            fn enter(
                &mut self,
                term: &KernelTerm,
                scope: &BindingStack,
            ) -> WalkResult<Step<KernelTerm>> {
                match self.0(term, scope)? {
                    Some(mapped) if mapped.ty() != term.ty() => Err(WalkError::Invalid),
                    Some(mapped) => Ok(Step::Done(mapped)),
                    None => Ok(Step::Descend),
                }
            }
            fn finish(
                &mut self,
                term: &KernelTerm,
                _: &BindingStack,
                inputs: Vec<KernelTerm>,
            ) -> WalkResult<KernelTerm> {
                term.rebuild(inputs).ok_or(WalkError::Invalid)
            }
        }
        self.fold_scoped(&mut Transform(&mut replace))
    }
}

/// A projection of an ordinary term DAG, e.g. the connectives of a guard.
/// The consumer selects *whether* to descend. Operand order and arity still
/// come from the common description. Each reader retains its error type and
/// its active-scope cache across requests.
impl KernelTerm {
    pub(in crate::kernel) fn fold_selected<T: Clone, E>(
        &self,
        mut cached: impl FnMut(&Self) -> Option<T>,
        descend: impl Fn(&Self) -> bool,
        mut leaf: impl FnMut(&Self) -> Result<T, E>,
        mut finish: impl FnMut(&Self, Vec<T>) -> Result<T, E>,
    ) -> Result<T, E> {
        struct Selected<'a, T, E> {
            cached: &'a mut dyn FnMut(&KernelTerm) -> Option<T>,
            descend: &'a dyn Fn(&KernelTerm) -> bool,
            leaf: &'a mut dyn FnMut(&KernelTerm) -> Result<T, E>,
            finish: &'a mut dyn FnMut(&KernelTerm, Vec<T>) -> Result<T, E>,
            error: Option<E>,
        }
        impl<T: Clone, E> Operation for Selected<'_, T, E> {
            type Value = T;
            fn visits(&self) -> Visits {
                Visits::Intrinsic
            }
            // These projections include infallible readers. The owner of
            // each checked query observes its budget at its own checkpoint.
            fn checkpoint(&mut self, _: usize) -> WalkResult<()> {
                Ok(())
            }
            fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<T>> {
                if let Some(result) = (self.cached)(term) {
                    return Ok(Step::Done(result));
                }
                // Charge once for a miss across the local and owner caches.
                crate::instrumentation::record_deterministic_work(1);
                if (self.descend)(term) {
                    return Ok(Step::Descend);
                }
                (self.leaf)(term).map(Step::Done).map_err(|error| {
                    self.error = Some(error);
                    WalkError::Invalid
                })
            }
            fn finish(
                &mut self,
                term: &KernelTerm,
                _: &BindingStack,
                inputs: Vec<T>,
            ) -> WalkResult<T> {
                (self.finish)(term, inputs).map_err(|error| {
                    self.error = Some(error);
                    WalkError::Invalid
                })
            }
        }
        let mut operation = Selected {
            cached: &mut cached,
            descend: &descend,
            leaf: &mut leaf,
            finish: &mut finish,
            error: None,
        };
        self.fold_scoped(&mut operation)
            .map_err(|_| operation.error.expect("only ordinary nodes selected"))
    }
}
