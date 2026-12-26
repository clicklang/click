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

/// Whether `name` holds a pointer into an allocation `state` knows freed, or
/// one a loop may have left freed.
pub(in crate::kernel) fn local_may_be_freed(
    state: &ExecutionState,
    name: &BindingName,
    assumptions: &PureFactContext,
) -> bool {
    state.locals.get(name).is_some_and(|value| {
        value.pointer().is_some_and(|pointer| {
            crate::kernel::eval::freed_shared_pointer_use(state, pointer.shared(), assumptions)
                .is_some()
        })
    })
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
                && local_may_be_freed(state, name, assumptions)
        })?;
    Some(format!(
        "the next pass of the loop may read the local `{name}`, which this pass leaves pointing into a freed allocation"
    ))
}

/// The locals of `head` that a pass ending in `state` leaves freed.
pub(in crate::kernel) fn locals_left_freed(
    head: &LoopHead,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<BindingName> {
    head.overwritten
        .iter()
        .filter(|(name, block)| {
            let unchanged = state
                .locals
                .get(*name)
                .and_then(|value| value.pointer())
                .is_some_and(|pointer| pointer.address().base == **block);
            !unchanged && local_may_be_freed(state, name, assumptions)
        })
        .map(|(name, _)| name.clone())
        .collect()
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/overwritten_locals.rs");
}
