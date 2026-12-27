//! Pointer locals a loop pass may leave freed.
//!
//! After a loop, and at the start of each pass, the head knows a local the
//! loop assigns only as an unknown value. A pass that ends with the local
//! pointing into a freed allocation must not make that value usable. A local
//! every pass assigns before reading it may end that way, and its unknown
//! value is marked. Any other local may be read by the next pass, so a pass
//! may not end with it freed. Which kind a local is taken for decides only
//! which of the two refusals applies.

use super::*;
use crate::kernel::spec::walk::SpecNode;
use crate::kernel::termination::collect_spec_program_reads;
use crate::persistent::PersistentMap;

/// The pointer locals a pass of `body` may leave freed: those it assigns
/// before it reads them, and those whose address is taken that some path
/// frees last. The second kind could not return to the head otherwise, so
/// marking one loses nothing. The loop's own clauses are read at every head.
/// Two walks of the loop.
pub(super) fn pointers_overwritten_before_read(
    entry: &ExecutionState,
    body: &ProgramStatement,
    escaped: &BTreeSet<BindingName>,
    invariant_checks: &[LoopInvariantCheck],
    resource_specs: &[ResourceSpec],
    effect_checks: &[LoopEffectCheck],
) -> BTreeSet<BindingName> {
    let mut names = BTreeSet::new();
    // A pass that ends no object leaves no local freed. If one did all the
    // same, it could not return to the head.
    if entry.has_no_stale_pointers() && !may_end_an_object(body) {
        return names;
    }
    collect_loop_modified_locals(body, &mut names);
    let is_pointer = |name: &BindingName| {
        let value = entry.locals.get(name);
        value.is_some_and(|value| value.pointer().is_some())
    };
    names.retain(|name| !escaped.contains(name) && is_pointer(name));
    let mut freed_last = BTreeSet::new();
    if !escaped.is_empty() {
        let mut open = PersistentMap::default();
        for name in escaped {
            open.insert(name.clone(), ());
        }
        frees_last(body, &mut Some(open), &mut freed_last);
        freed_last.retain(|name| is_pointer(name));
    }
    if names.is_empty() && freed_last.is_empty() {
        return names;
    }
    let mut read = BTreeSet::new();
    for check in invariant_checks {
        collect_spec_program_reads(SpecNode::Proposition(check.proposition()), &mut read);
    }
    for resource in resource_specs {
        clause_reads(resource, &mut read);
    }
    for check in effect_checks {
        let LoopEffect::Mutable(segments) = check.effect();
        for segment in segments {
            segment_reads(segment, &mut read);
        }
    }
    freed_last.retain(|name| !read.contains(name));
    reads_before_assignment(body, &names, &mut Some(Default::default()), &mut read);
    names.retain(|name| !read.contains(name));
    names.extend(freed_last);
    names
}

/// Whether `statement` may end the lifetime of a block or a local.
fn may_end_an_object(statement: &ProgramStatement) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    match statement {
        ProgramStatement::Skip
        | ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::Declare { .. }
        | ProgramStatement::DeclareAggregate { .. }
        | ProgramStatement::CopyAggregate { .. }
        | ProgramStatement::Assign { .. }
        | ProgramStatement::StepValue { .. }
        | ProgramStatement::HeapAllocate { .. }
        | ProgramStatement::Assert { .. }
        | ProgramStatement::Return(_)
        | ProgramStatement::Store { .. }
        | ProgramStatement::TypedStore { .. }
        | ProgramStatement::LoopTest { .. } => false,
        ProgramStatement::Seq(items) => items.iter().any(|item| may_end_an_object(item)),
        ProgramStatement::If {
            then_branch,
            else_branch,
            ..
        } => may_end_an_object(then_branch) || may_end_an_object(else_branch),
        _ => true,
    }
}

/// Add to `freed` the locals in `open` that some path through `statement`
/// frees with no later write to them, and take from `open` those the
/// statement may write or free. The walk is backward: `open` holds the locals
/// nothing after the statement writes, or `None` where it cannot be reached
/// from the end of the pass.
fn frees_last(
    statement: &ProgramStatement,
    open: &mut Option<PersistentMap<BindingName, ()>>,
    freed: &mut BTreeSet<BindingName>,
) {
    crate::instrumentation::record_deterministic_work(1);
    let Some(names) = open else {
        return;
    };
    match statement {
        ProgramStatement::HeapFree { pointer } => {
            let mut pointer = pointer;
            while let ProgramExpression::Cast { expression, .. } = pointer {
                pointer = expression;
            }
            if let ProgramExpression::Variable(name) = pointer
                && names.contains_key(name)
            {
                names.remove(name);
                freed.insert(name.clone());
            }
        }
        ProgramStatement::Assign { name, .. } => {
            names.remove(name);
        }
        ProgramStatement::Seq(items) => {
            for item in items.iter().rev() {
                frees_last(item, open, freed);
            }
        }
        ProgramStatement::If {
            then_branch,
            else_branch,
            ..
        } => {
            let mut otherwise = open.clone();
            frees_last(then_branch, open, freed);
            frees_last(else_branch, &mut otherwise, freed);
            *open = match (open.take(), otherwise) {
                (Some(left), Some(right)) => Some(held_by_both(left, &right)),
                (one, other) => one.or(other),
            };
        }
        ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::Return(_)
        | ProgramStatement::Throw(_)
        | ProgramStatement::ThrowOpaque(_) => *open = None,
        ProgramStatement::TypedStore { value_type, .. } if !value_type.is_pointer() => {}
        ProgramStatement::Skip
        | ProgramStatement::Declare { .. }
        | ProgramStatement::Assert { .. }
        | ProgramStatement::LoopTest { .. }
        | ProgramStatement::StepValue { .. }
        | ProgramStatement::EndAutomaticLifetimes { .. } => {}
        // Any other statement may write a local through its address.
        _ => *names = PersistentMap::default(),
    }
}

fn segment_reads(segment: &MemorySegment, read: &mut BTreeSet<BindingName>) {
    for bound in [&segment.base, &segment.start, &segment.end] {
        collect_variable_names(bound, read);
    }
    if let Some(guard) = segment.guard() {
        collect_spec_program_reads(SpecNode::Proposition(guard), read);
    }
}

fn clause_reads(clause: &ResourceSpec, read: &mut BTreeSet<BindingName>) {
    if let Some((_, low, high)) = clause.view_iteration.as_deref() {
        collect_variable_names(low, read);
        collect_variable_names(high, read);
    }
    if let ResourceQuantity::Count(quantity) = clause.quantity() {
        collect_variable_names(quantity, read);
    }
    let mut term = clause.term();
    while let ResourceTerm::Instance { resource, .. } = term {
        term = resource;
    }
    match term {
        ResourceTerm::Instance { .. } => {}
        ResourceTerm::PopulationAuthority { protected, .. } => {
            clause_reads(&protected.resource, read)
        }
        ResourceTerm::MutexGuard { mutex, .. } | ResourceTerm::MutexLive { mutex, .. } => {
            collect_variable_names(mutex, read)
        }
        ResourceTerm::MutexUse {
            mutex, protected, ..
        } => {
            collect_variable_names(mutex, read);
            if let Some(protected) = protected {
                clause_reads(&protected.resource, read);
            }
        }
        ResourceTerm::Publication { flag, payload, .. } => {
            collect_variable_names(flag, read);
            clause_reads(&payload.resource, read);
        }
        ResourceTerm::Memory(segment) => segment_reads(segment, read),
        ResourceTerm::Iterated(iterated) => {
            for expression in iterated.expressions() {
                collect_variable_names(expression, read);
            }
        }
        ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
            for argument in arguments {
                collect_spec_program_reads(SpecNode::Expression(argument), read);
            }
        }
    }
}

/// Add to `read` the reads `statement` makes of a local not in `assigned`,
/// and to `assigned` the `names` every path through it assigns. `None` is a
/// point no path reaches.
fn reads_before_assignment(
    statement: &ProgramStatement,
    names: &BTreeSet<BindingName>,
    assigned: &mut Option<PersistentMap<BindingName, ()>>,
    read: &mut BTreeSet<BindingName>,
) {
    crate::instrumentation::record_deterministic_work(1);
    let Some(before) = assigned else {
        return;
    };
    // A loop's test runs at the head, before the pass, wherever it is listed.
    let at_head = matches!(statement, ProgramStatement::LoopTest { .. });
    visit_direct_expressions(statement, IndirectCallees::Include, &mut |expression| {
        let mut found = BTreeSet::new();
        collect_variable_names(expression, &mut found);
        read.extend(
            found
                .into_iter()
                .filter(|name| names.contains(name) && (at_head || !before.contains_key(name))),
        );
    });
    match statement {
        ProgramStatement::Assign { name, .. }
        | ProgramStatement::HeapAllocate { target: name, .. }
            if names.contains(name) =>
        {
            before.insert(name.clone(), ());
        }
        ProgramStatement::Seq(items) => {
            for item in items.iter() {
                reads_before_assignment(item, names, assigned, read);
            }
        }
        ProgramStatement::If {
            then_branch,
            else_branch,
            ..
        } => {
            let mut otherwise = Some(before.clone());
            reads_before_assignment(then_branch, names, assigned, read);
            reads_before_assignment(else_branch, names, &mut otherwise, read);
            *assigned = match (assigned.take(), otherwise) {
                (Some(left), Some(right)) => Some(held_by_both(left, &right)),
                (one, other) => one.or(other),
            };
        }
        ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::Return(_)
        | ProgramStatement::Throw(_)
        | ProgramStatement::ThrowOpaque(_) => *assigned = None,
        // What these assign may not be assigned after them.
        _ => for_each_statement_child(statement, |child| {
            reads_before_assignment(child, names, &mut Some(before.clone()), read);
        }),
    }
}

/// The names in both maps, which two branches made from one: the walk is over
/// what the branches changed.
fn held_by_both(
    left: PersistentMap<BindingName, ()>,
    right: &PersistentMap<BindingName, ()>,
) -> PersistentMap<BindingName, ()> {
    let mut both = left.clone();
    for (name, _, on_right) in left.changed_entries(right) {
        if on_right.is_none() {
            both.remove(name);
        }
    }
    both
}

/// Why a pointer some loop pass may have left freed is not usable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum FreedMark {
    /// Some path left it freed.
    Freed,
    /// It is freed only if one of these loop heads' unknown values is, and the
    /// passes of those loops are still being checked.
    OnlyIf(std::sync::Arc<BTreeSet<AddressBase>>),
}

impl FreedMark {
    /// The mark of the unknown value `block` stands for at its own head.
    pub(super) fn of_head(block: &AddressBase) -> Self {
        Self::OnlyIf(BTreeSet::from([block.clone()]).into())
    }

    /// The mark of a value that may be the one `left` marks or `right` does.
    pub(in crate::kernel) fn either(left: Option<Self>, right: Self) -> Self {
        match (left, right) {
            (None, mark) => mark,
            (Some(Self::OnlyIf(left)), Self::OnlyIf(right)) => {
                if right.is_subset(&left) {
                    return Self::OnlyIf(left);
                }
                Self::OnlyIf(left.union(&right).cloned().collect::<BTreeSet<_>>().into())
            }
            _ => Self::Freed,
        }
    }

    pub(in crate::kernel) fn renamed(
        &self,
        renamed: impl FnMut(&AddressBase) -> AddressBase,
    ) -> Self {
        match self {
            Self::Freed => Self::Freed,
            Self::OnlyIf(heads) => {
                Self::OnlyIf(heads.iter().map(renamed).collect::<BTreeSet<_>>().into())
            }
        }
    }
}

/// Why `name` may hold a pointer into a freed allocation at `state`, if it may.
pub(in crate::kernel) fn local_freed_mark(
    state: &ExecutionState,
    name: &BindingName,
    assumptions: &PureFactContext,
) -> Option<FreedMark> {
    let pointer = state.locals.get(name)?.pointer()?;
    crate::kernel::eval::freed_shared_pointer_use(state, pointer.shared(), assumptions)?;
    let mark = state.maybe_freed.get(&pointer.address().base);
    Some(mark.cloned().unwrap_or(FreedMark::Freed))
}

/// Why a pass ending in `state` may not return to `head`: it leaves freed a
/// local that a pass may read before assigning it.
pub(super) fn freed_local_read_next_pass(
    head: &LoopHead,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<String> {
    let name = head
        .body
        .locals
        .differing_names(&state.locals)
        .find(|name| {
            // A local the head has no value for cannot be read before it is
            // assigned, whatever the last pass left in it.
            head.body.locals.get(name).is_some()
                && !head.overwritten.contains_key(*name)
                && local_freed_mark(state, name, assumptions).is_some()
        })?;
    Some(format!(
        "the next pass of the loop may read the local `{name}`, which this pass leaves pointing into a freed allocation"
    ))
}

/// The overwritten locals of a loop's head that its passes leave freed.
#[derive(Clone, Debug, Default)]
pub struct LocalsLeftFreed(
    BTreeMap<AddressBase, FreedMark>,
    BTreeSet<super::freed_cells::LeftCell>,
);

impl LocalsLeftFreed {
    /// Add the locals of `head` that a pass ending in `state` leaves freed.
    pub(in crate::kernel) fn note_pass(
        &mut self,
        head: &LoopHead,
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) {
        for (name, block) in &head.overwritten {
            if let Some(mark) = local_freed_mark(state, name, assumptions) {
                let mark = FreedMark::either(self.0.remove(block), mark);
                self.0.insert(block.clone(), mark);
            }
        }
        let left = super::freed_cells::cells_left_freed(head, state, assumptions);
        self.1.extend(left);
        self.1 = super::freed_cells::bounded(std::mem::take(&mut self.1));
    }
}

/// What the marks of a head's overwritten locals become once every pass is
/// checked: `None` for a value that no pass, nor the way in, left freed.
#[derive(Clone, Debug, Default)]
pub(super) struct SettledMarks(
    BTreeMap<AddressBase, Option<FreedMark>>,
    std::sync::Arc<BTreeSet<super::freed_cells::LeftCell>>,
);

impl SettledMarks {
    /// `mark` with the settled heads it names replaced by what they became.
    fn settle(&self, mark: &FreedMark) -> Option<FreedMark> {
        let FreedMark::OnlyIf(heads) = mark else {
            return Some(mark.clone());
        };
        let mut result = None;
        for head in heads.iter() {
            let became = match self.0.get(head) {
                Some(settled) => settled.clone(),
                None => Some(FreedMark::of_head(head)),
            };
            if let Some(became) = became {
                result = Some(FreedMark::either(result, became));
            }
        }
        result
    }

    /// File the cells the passes left freed under the loop's step.
    fn file_cells(
        &self,
        step: Option<crate::kernel::primitives::program_point::ProgramPointId>,
        state: &mut ExecutionState,
    ) {
        if let Some(step) = step
            && (!self.1.is_empty() || state.cells_across_loops.contains_key(&step))
        {
            let across = super::CellsAcrossLoop {
                entry: state
                    .cells_across_loops
                    .get(&step)
                    .and_then(|across| across.entry.clone()),
                left: self.1.clone(),
                expected: None,
            };
            state.cells_across_loops.insert(step, across.into());
        }
    }

    /// Settle the marks `state` got inside the loop of `head`.
    pub(super) fn apply(&self, head: &LoopHead, state: &mut ExecutionState) {
        self.file_cells(head.step, state);
        if self.0.is_empty() {
            return;
        }
        let marks = state.maybe_freed.clone();
        for (block, _, mark) in head.entry.maybe_freed.changed_entries(&marks) {
            if let Some(mark) = mark {
                match self.settle(mark) {
                    Some(settled) => state.maybe_freed.insert(block.clone(), settled),
                    None => state.maybe_freed.remove(block),
                };
            }
        }
    }
}

/// Settle the marks of `head`: only a local that some pass, or the way in at
/// `entry`, leaves freed stays unusable once the loop is done. A pass that
/// ends with the value of another head's local leaves it freed only if that
/// one is, so this is the least set of marks the passes support.
pub(super) fn settle_marks<'a>(
    head: &mut LoopHead,
    passes: impl Iterator<Item = &'a LocalsLeftFreed> + Clone,
    entry: &ExecutionState,
    assumptions: &PureFactContext,
) {
    let mut supported = LocalsLeftFreed::default();
    supported.note_pass(head, entry, assumptions);
    let cells = passes
        .clone()
        .flat_map(|pass| pass.1.iter().cloned())
        .collect::<BTreeSet<_>>();
    for (block, mark) in passes.flat_map(|pass| &pass.0) {
        let mark = FreedMark::either(supported.0.remove(block), mark.clone());
        supported.0.insert(block.clone(), mark);
    }
    let blocks = std::mem::take(&mut head.overwritten);
    let mut settled = SettledMarks(
        blocks.into_values().map(|block| (block, None)).collect(),
        super::freed_cells::bounded(cells).into(),
    );
    let mut dependents: BTreeMap<&AddressBase, Vec<&AddressBase>> = BTreeMap::new();
    for (block, mark) in &supported.0 {
        if let FreedMark::OnlyIf(heads) = mark {
            for on in heads.iter().filter(|on| *on != block) {
                dependents.entry(on).or_default().push(block);
            }
        }
    }
    let mut open = supported.0.keys().collect::<Vec<_>>();
    while let Some(block) = open.pop() {
        crate::instrumentation::record_deterministic_work(1);
        let became = settled.settle(&supported.0[block]);
        if settled.0.get(block) != Some(&became) {
            settled.0.insert(block.clone(), became);
            open.extend(dependents.get(block).into_iter().flatten());
        }
    }
    for state in [&mut head.top, &mut head.guard] {
        for (block, mark) in &settled.0 {
            match mark {
                Some(mark) => state.maybe_freed.insert(block.clone(), mark.clone()),
                None => state.maybe_freed.remove(block),
            };
        }
        settled.file_cells(head.step, state);
    }
    head.settled_marks = settled;
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/overwritten_locals.rs");
}
