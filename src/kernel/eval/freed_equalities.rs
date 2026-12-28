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
    for block in &open {
        exit.note_stale_cell_of(block);
    }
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
        if pointer.base == AddressBase::ExternalArgument {
            let freed = self.maybe_freed_arguments.contains_key(&pointer.offset)
                || freed_allocation_at(self, pointer, context).is_some();
            if freed {
                self.mark_freed(pointer);
            }
            return freed;
        }
        if self.maybe_freed.contains_key(&pointer.base) {
            return true;
        }
        let freed = freed_allocation_at(self, pointer, context).is_some();
        if freed {
            self.mark_freed(pointer);
        }
        freed
    }

    /// Mark `pointer` as one into a freed block. The caller's pointers share a
    /// block, so one of them is marked by its offset.
    pub(in crate::kernel) fn mark_freed(&mut self, pointer: &Address) {
        self.note_stale_cell_of(pointer);
        if pointer.base == AddressBase::ExternalArgument {
            self.maybe_freed_arguments
                .insert(pointer.offset.clone(), ());
        } else {
            self.maybe_freed
                .insert(pointer.base.clone(), FreedMark::Freed);
        }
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
        for pointer in arm.pointers_equated_since(split) {
            crate::instrumentation::record_deterministic_work(1);
            self.mark_if_freed(&pointer, arm);
        }
    }

    /// Note the cell that the stale `pointer` was read from, if it was.
    fn note_stale_cell_of(&mut self, pointer: &Address) {
        if let Some(read) = pointer.as_loaded_value() {
            self.once_stale_cells
                .insert(read.defining_address.clone(), ());
        }
    }

    /// Whether an equality placed `pointer`, or the caller's pointer it is an
    /// offset from, in a block this path freed.
    pub(super) fn is_freed_argument(&self, pointer: &Address) -> bool {
        if self.maybe_freed_arguments.is_empty() || pointer.base != AddressBase::ExternalArgument {
            return false;
        }
        let mut offset = &pointer.offset;
        loop {
            if self.maybe_freed_arguments.contains_key(offset) {
                return true;
            }
            let OffsetView::Add(from, _) = offset.view() else {
                return false;
            };
            offset = from;
        }
    }

    /// Record the arms that this state joins, for later uses of what they
    /// left in memory. Of the cells, it visits those either arm changed since
    /// `split`.
    pub(in crate::kernel) fn note_joined_arms(
        &mut self,
        split: &Self,
        arms: [&Self; 2],
        facts: [&PureFactContext; 2],
    ) {
        if !reasons::on() && arms.iter().all(|arm| arm.has_no_stale_pointers()) {
            return;
        }
        reasons::arms_learned(self, arms, facts);
        let before = &split.memory().cells;
        for changed in arms {
            let after = &changed.memory().cells;
            // The second walk finds the cells whose value the arm forgot.
            let cells = after
                .changed_concrete_cells(Some(before))
                .into_iter()
                .chain(before.changed_concrete_cells(Some(after)));
            for (cell, _) in cells {
                crate::instrumentation::record_deterministic_work(1);
                let stale = arms.iter().zip(facts).any(|(arm, facts)| {
                    let held = arm.memory().known_value(cell);
                    held.is_some_and(|held| {
                        expression::freed_pointer_use(arm, &held, facts).is_some()
                    })
                });
                if stale {
                    self.once_stale_cells.insert(cell.clone(), ());
                }
            }
        }
        if let Some(point) = self.program_point().id() {
            let arms = [0, 1].map(|index| {
                let mut arm = arms[index].clone();
                // This state holds the arms' earlier joins.
                arm.joined_since = Default::default();
                (arm, facts[index].clone())
            });
            let joined = JoinedArms {
                arms,
                usable: Default::default(),
            };
            self.joined_since.insert(point, std::sync::Arc::new(joined));
        }
    }
}

/// The arms of a join, each with its facts.
#[derive(Debug)]
pub(in crate::kernel) struct JoinedArms {
    arms: [(ExecutionState, PureFactContext); 2],
    /// The cells that no arm left a stale pointer in, as far as asked, so that
    /// each is asked about once however many uses follow.
    usable: std::sync::Mutex<BTreeSet<Address>>,
}

impl JoinedArms {
    pub(in crate::kernel) fn arms(&self) -> &[(ExecutionState, PureFactContext); 2] {
        &self.arms
    }
}

/// The mark of `pointer`, read from a cell after a join, if some arm left a
/// stale pointer in the cell. An arm's own cell may come from an earlier join,
/// whose arms are asked in turn.
pub(in crate::kernel) fn joined_stale_mark(
    state: &ExecutionState,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Option<FreedMark> {
    if state.joined_since.is_empty() || expression::known_null(pointer.clone(), assumptions) {
        return None;
    }
    let mut open = Vec::new();
    let mut asked = Vec::new();
    let mut found = stale_or_joined(state, state, pointer, assumptions, &mut open);
    let mut seen = BTreeSet::new();
    while let Some((joined, cell)) = open.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if matches!(found, Some(FreedMark::Freed | FreedMark::Ended)) {
            return found;
        }
        if !seen.insert((std::sync::Arc::as_ptr(joined), cell.clone()))
            || joined.usable.lock().expect("usable cells").contains(&cell)
        {
            continue;
        }
        for (arm, facts) in &joined.arms {
            let held = arm.memory().known_value(&cell).unwrap_or_else(|| {
                arm.program_point()
                    .symbolic_pointer_version_load(&cell, ProgramType::Void.ptr())
            });
            let Some(held) = held.pointer() else {
                continue;
            };
            let address = held.address();
            if expression::known_null(address.clone(), facts) {
                continue;
            }
            let mark = match arm.maybe_freed.get(&address.base) {
                Some(mark) => state.mark_by_now(mark),
                None => expression::freed_shared_pointer_use(arm, held.shared(), facts)
                    .map(|refusal| FreedMark::of_refusal(&refusal)),
            };
            let earlier = stale_or_joined(state, arm, address, facts, &mut open);
            for mark in mark.into_iter().chain(earlier) {
                found = Some(FreedMark::either(found, mark));
            }
        }
        asked.push((joined, cell));
    }
    if found.is_none() {
        for (joined, cell) in asked {
            joined.usable.lock().expect("usable cells").insert(cell);
        }
    }
    found
}

/// The mark of `pointer` at `at`, a state on the path to `state`, or of what
/// its cell held before the last few steps kept it. Adds to `open` each join it
/// may come from.
fn stale_or_joined<'a>(
    state: &'a ExecutionState,
    at: &ExecutionState,
    pointer: &Address,
    assumptions: &PureFactContext,
    open: &mut Vec<(&'a std::sync::Arc<JoinedArms>, Address)>,
) -> Option<FreedMark> {
    let mut place = pointer.clone();
    let mut member = None;
    for _ in 0..=expression::KEPT_STEPS {
        if let Some(mark) = at.maybe_freed.get(&place.base)
            && let Some(mark) = state.mark_by_now(mark)
        {
            return Some(mark);
        }
        let read = place.as_loaded_value()?;
        if let Some(joined) = read.point.id().and_then(|id| state.joined_since.get(&id))
            && state.once_stale_cells.contains_key(&read.defining_address)
        {
            open.push((joined, read.defining_address.clone()));
        }
        place = at.read_before_kept(&place, &mut member, assumptions)?;
    }
    None
}

impl ExecutionState {
    /// What `mark`, made earlier on this path, says now that the loops it
    /// waited on may be checked: a head no longer marked was never left stale.
    fn mark_by_now(&self, mark: &FreedMark) -> Option<FreedMark> {
        let FreedMark::OnlyIf(heads) = mark else {
            return Some(mark.clone());
        };
        heads
            .iter()
            .filter_map(|head| self.maybe_freed.get(head).cloned())
            .reduce(|left, right| FreedMark::either(Some(left), right))
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/eval/freed_equalities.rs");
}
