//! Marks of pointers known to be freed only by an equality.
//!
//! A join keeps few of its arms' facts, so a later use of a pointer can't ask
//! which freed one it equals. The pointer is marked while the fact is held, and
//! joins keep the marks.

use super::*;
use crate::kernel::loops::FreedMark;
use crate::kernel::primitives::HashedOrdMapChange;

/// Mark each pointer that the facts here equate with one into a block that
/// `statement` freed. Visits the pointers equated with those blocks, directly
/// or in a chain.
pub(super) fn mark_pointers_equal_to_freed(
    entry: &ExecutionState,
    statement: &ProgramStatement,
    path: &mut StatementExecutionPath,
    assumptions: &PureFactContext,
) {
    // The statements inside these have marked theirs.
    if matches!(
        statement,
        ProgramStatement::If { .. }
            | ProgramStatement::Loop { .. }
            | ProgramStatement::Switch { .. }
            | ProgramStatement::TryCatchInt32 { .. }
            | ProgramStatement::UnwindCleanup { .. }
    ) {
        return;
    }
    let Some(exit) = path.outcome.state_mut() else {
        return;
    };
    if exit.memory().shares_heap_deallocations_with(entry.memory()) {
        return;
    }
    let context = assumptions_with_path_context(assumptions, &path.facts, &path.obligations);
    mark_pointers_equal_to_freed_since(entry, exit, &context);
}

/// Mark in `exit` each pointer that `context` equates with one into a block
/// freed since `entry`.
fn mark_pointers_equal_to_freed_since(
    entry: &ExecutionState,
    exit: &mut ExecutionState,
    context: &PureFactContext,
) {
    let before = &entry.memory().heap.deallocated_allocations;
    let after = &exit.memory().heap.deallocated_allocations;
    let mut open = before
        .diff(after)
        .filter_map(|change| match change {
            HashedOrdMapChange::Added(block) => Some(block.clone()),
            HashedOrdMapChange::Removed(_) | HashedOrdMapChange::Changed(_) => None,
        })
        .collect::<Vec<_>>();
    let mut seen = open.iter().cloned().collect::<BTreeSet<_>>();
    while let Some(pointer) = open.pop() {
        let aliases = context
            .aliased_pointers_on_line_of(&pointer)
            .flat_map(|place| context.exact_pointer_aliases(place));
        for alias in aliases {
            crate::instrumentation::record_deterministic_work(1);
            if !seen.contains(alias) && exit.mark_if_freed(alias, context) {
                seen.insert(alias.clone());
                open.push(alias.clone());
            }
        }
    }
}

impl ExecutionState {
    /// Mark `pointer` if `context` shows that it points into a freed block.
    fn mark_if_freed(&mut self, pointer: &Address, context: &PureFactContext) -> bool {
        // All the caller's pointers share one block, so none is marked.
        if pointer.base == AddressBase::ExternalArgument {
            return freed_allocation_at(self, pointer, context).is_some();
        }
        if self.maybe_freed.contains_key(&pointer.base) {
            return true;
        }
        let freed = freed_allocation_at(self, pointer, context).is_some();
        if freed {
            self.maybe_freed
                .insert(pointer.base.clone(), FreedMark::Freed);
        }
        freed
    }

    /// Mark the pointers whose equality with a freed one an arm learned: a
    /// call's contract can state it under a condition that only the arm
    /// decides. Visits the equalities that `split`, the arm's start, lacks.
    pub(in crate::kernel) fn mark_equalities_learned_since(
        &mut self,
        split: &PureFactContext,
        arm: &PureFactContext,
    ) {
        if self.memory().heap_has_no_stale_pointers() {
            return;
        }
        let learned = split
            .pointer_aliases()
            .changed_entries(arm.pointer_aliases())
            .filter(|(_, _, after)| after.is_some())
            .map(|(pointer, _, _)| pointer.clone())
            .collect::<Vec<_>>();
        for pointer in learned {
            crate::instrumentation::record_deterministic_work(1);
            self.mark_if_freed(&pointer, arm);
        }
    }

    /// Mark what this joined state reads from each memory cell that `arm` ended
    /// with a stale pointer in. Visits the marks and the written cells that
    /// `split`, the arm's start, lacks.
    pub(in crate::kernel) fn keep_stale_cells_of(
        &mut self,
        arm: &Self,
        split: &Self,
        facts: &PureFactContext,
    ) {
        let joined = self.program_point();
        let ended = arm.program_point();
        let value = |point: &crate::kernel::ProgramPoint, cell: &Address| {
            let read = point.symbolic_pointer_version_load(cell, ProgramType::Void.ptr());
            read.pointer().map(|pointer| pointer.address().base.clone())
        };
        let mut marks = Vec::new();
        for (block, _, mark) in split.maybe_freed.changed_entries(&arm.maybe_freed) {
            crate::instrumentation::record_deterministic_work(1);
            if let (AddressBase::Load(load), Some(mark)) = (block, mark)
                && value(&ended, load.cell()).as_ref() == Some(block)
                && let Some(read) = value(&joined, load.cell())
            {
                marks.push((read, mark.clone()));
            }
        }
        let cells = &arm.memory().cells;
        for (cell, _) in cells.changed_concrete_cells(Some(&split.memory().cells)) {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(held @ ProgramValue::Pointer(_)) = arm.memory().known_value(cell)
                && let Some(refusal) = expression::freed_pointer_use(arm, &held, facts)
                && let Some(read) = value(&joined, cell)
            {
                marks.push((read, FreedMark::of_refusal(&refusal)));
            }
        }
        for (read, mark) in marks {
            let mark = FreedMark::either(self.maybe_freed.get(&read).cloned(), mark);
            self.maybe_freed.insert(read, mark);
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/eval/freed_equalities.rs");
}
