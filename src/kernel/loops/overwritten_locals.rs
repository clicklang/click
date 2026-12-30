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
use crate::kernel::eval::freed_allocation_at;
use crate::kernel::spec::walk::SpecNode;
use crate::kernel::termination::collect_spec_program_reads;
use crate::persistent::PersistentMap;

/// The pointer locals a pass of `body` may leave freed: those it assigns
/// before it reads them through their name or a pointer, and those whose
/// address is taken that some path frees last. The second kind could not
/// return to the head otherwise, so marking one loses nothing. The loop's own
/// clauses are read at every head. Two walks of the loop.
#[allow(clippy::too_many_arguments)]
pub(super) fn pointers_overwritten_before_read(
    entry: &ExecutionState,
    body: &ProgramStatement,
    escaped: &BTreeSet<BindingName>,
    may_write_memory: bool,
    calls: &CallsThatFree<'_>,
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
    names.retain(|name| is_pointer(name));
    let set = |names: &mut dyn Iterator<Item = &BindingName>| {
        let mut set = PersistentMap::default();
        for name in names {
            set.insert(name.clone(), ());
        }
        set
    };
    let mut freed_last = BTreeSet::new();
    if !escaped.is_empty() {
        let open = set(&mut escaped.iter());
        frees_last(body, calls, &mut Some(open), &mut freed_last);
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
    // `escaped` is known only for a body that may write memory. Any other body
    // can still read a local through a pointer.
    let reachable = |name: &&BindingName| {
        if may_write_memory {
            return escaped.contains(*name);
        }
        let slot = SymbolicMemory::local_pointer((*name).clone());
        !crate::kernel::primitives::block_is_never_address_taken_local(&slot.base)
    };
    let start = ReadsSoFar {
        assigned: PersistentMap::default(),
        reachable: set(&mut names.iter().filter(reachable)),
    };
    reads_before_assignment(body, &names, calls, &mut Some(start), &mut read);
    names.retain(|name| !read.contains(name));
    names.extend(freed_last);
    names
}

/// What the contracts of the functions a loop calls say about their pointer
/// arguments.
pub(super) struct CallsThatFree<'a> {
    environment: Option<&'a ExecutionEnvironment>,
    definitions: &'a [CompositeResourceDefinition],
    by_name: std::cell::OnceCell<BTreeMap<&'a str, &'a CompositeResourceDefinition>>,
}

/// The locals a call may read or write through the pointers it is given.
enum Reached<'a> {
    /// Those whose addresses are arguments.
    Only(Vec<&'a BindingName>),
    /// Any whose address is taken.
    Any,
}

impl<'a> CallsThatFree<'a> {
    pub(super) fn new(
        environment: Option<&'a ExecutionEnvironment>,
        definitions: &'a [CompositeResourceDefinition],
    ) -> Self {
        Self {
            environment,
            definitions,
            by_name: Default::default(),
        }
    }

    /// Whether the call `statement` may free a block the caller had: it is
    /// given an allocation or a resource that may hold one, or its contract is
    /// not known here.
    fn call_may_free(&self, statement: &ProgramStatement) -> bool {
        let (ProgramStatement::Call {
            function_name,
            callee: None,
            dispatch: crate::kernel::CallDispatch::Direct,
            ..
        }
        | ProgramStatement::CallResult {
            function_name,
            callee: None,
            dispatch: crate::kernel::CallDispatch::Direct,
            ..
        }) = statement
        else {
            return true;
        };
        !self
            .environment
            .is_some_and(|environment| super::takes_no_block(environment, function_name))
    }

    /// Whether `function` consumes the allocation its parameter `index` points
    /// to, stated directly or in a resource of that parameter.
    fn consumes_block_of(&self, function: Option<&ProgramFunction>, index: usize) -> bool {
        let Some(function) = function else {
            return false;
        };
        let Some(parameter) = function.parameters().get(index) else {
            return false;
        };
        function
            .contract_interface()
            .resource_requires()
            .iter()
            .any(|clause| {
                crate::instrumentation::record_deterministic_work(1);
                clause.role() == ResourceTransferRole::Consume
                    && !clause.is_view()
                    && self.names_block_of(clause.term(), parameter.binding_name(), true)
            })
    }

    /// Whether `term` holds the allocation the pointer `name` points to.
    fn names_block_of(&self, term: &ResourceTerm, name: &BindingName, unfold: bool) -> bool {
        let is_name = |argument: &SpecExpression| {
            let SpecExpression::ProgramExpression(expression) = argument else {
                return false;
            };
            variable_under_casts(expression) == Some(name)
        };
        match term {
            ResourceTerm::Instance { resource, .. } => self.names_block_of(resource, name, unfold),
            ResourceTerm::Token {
                name: token,
                arguments,
                ..
            } => {
                token == ResourceFact::ALLOCATION_RESOURCE_NAME
                    && arguments.first().is_some_and(is_name)
            }
            ResourceTerm::Composite {
                name: resource,
                arguments,
                ..
            } if unfold => {
                let Some(index) = arguments.iter().position(is_name) else {
                    return false;
                };
                let by_name = self.by_name.get_or_init(|| {
                    let named = |definition: &'a CompositeResourceDefinition| {
                        crate::instrumentation::record_deterministic_work(1);
                        (definition.name(), definition)
                    };
                    self.definitions.iter().map(named).collect()
                });
                let Some(definition) = by_name.get(resource.as_str()) else {
                    return false;
                };
                let Some(parameter) = definition.parameters().get(index) else {
                    return false;
                };
                definition.contains().iter().any(|part| {
                    crate::instrumentation::record_deterministic_work(1);
                    self.names_block_of(part.term(), parameter.binding_name(), false)
                })
            }
            _ => false,
        }
    }

    /// The locals the call passes by name whose blocks it consumes, and what
    /// it may read or write through its other arguments.
    fn arguments<'s>(
        &self,
        function_name: &str,
        arguments: &'s [ProgramExpression],
    ) -> (Vec<&'s BindingName>, Reached<'s>) {
        let function = self
            .environment
            .and_then(|environment| environment.get_function(function_name));
        let mut freed = Vec::new();
        let mut reached = Reached::Only(Vec::new());
        for (index, argument) in arguments.iter().enumerate() {
            let name = variable_under_casts(argument);
            if self.consumes_block_of(function, index) {
                freed.extend(name);
                continue;
            }
            let parameter = function.and_then(|function| function.parameters().get(index));
            if parameter.is_some_and(|parameter| !parameter.program_type().is_pointer()) {
                continue;
            }
            let mut inner = argument;
            while let ProgramExpression::Cast { expression, .. } = inner {
                inner = expression;
            }
            match (inner, &mut reached) {
                (ProgramExpression::AddressOf(place), Reached::Only(names))
                    if matches!(&**place, ProgramExpression::Variable(_)) =>
                {
                    names.extend(variable_under_casts(place));
                }
                (ProgramExpression::Value(_) | ProgramExpression::StringLiteral(_), _) => {}
                _ => reached = Reached::Any,
            }
        }
        (freed, reached)
    }
}

fn variable_under_casts(mut expression: &ProgramExpression) -> Option<&BindingName> {
    while let ProgramExpression::Cast {
        expression: inner, ..
    } = expression
    {
        expression = inner;
    }
    match expression {
        ProgramExpression::Variable(name) => Some(name),
        _ => None,
    }
}

/// Add to `freed` the locals in `open` that some path through `statement`
/// frees with no later write to them, and take from `open` those the
/// statement may write or free. The walk is backward: `open` holds the locals
/// nothing after the statement writes, or `None` where it cannot be reached
/// from the end of the pass.
fn frees_last(
    statement: &ProgramStatement,
    calls: &CallsThatFree<'_>,
    open: &mut Option<PersistentMap<BindingName, ()>>,
    freed: &mut BTreeSet<BindingName>,
) {
    crate::instrumentation::record_deterministic_work(1);
    let Some(names) = open else {
        return;
    };
    match statement {
        ProgramStatement::HeapFree { pointer } => {
            if let Some(name) = variable_under_casts(pointer)
                && names.contains_key(name)
            {
                names.remove(name);
                freed.insert(name.clone());
            }
        }
        ProgramStatement::Assign { name, .. }
        | ProgramStatement::HeapAllocate { target: name, .. } => {
            names.remove(name);
        }
        ProgramStatement::Seq(items) => {
            for item in items.iter().rev() {
                frees_last(item, calls, open, freed);
            }
        }
        ProgramStatement::If {
            then_branch,
            else_branch,
            ..
        } => {
            let mut otherwise = open.clone();
            frees_last(then_branch, calls, open, freed);
            frees_last(else_branch, calls, &mut otherwise, freed);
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
        ProgramStatement::Call {
            function_name,
            arguments,
            callee: None,
            ..
        }
        | ProgramStatement::CallResult {
            function_name,
            arguments,
            callee: None,
            ..
        } => {
            let (consumed, reached) = calls.arguments(function_name, arguments);
            for name in consumed {
                if names.contains_key(name) {
                    names.remove(name);
                    freed.insert(name.clone());
                }
            }
            match reached {
                Reached::Any => *names = PersistentMap::default(),
                Reached::Only(written) => {
                    for name in written {
                        names.remove(name);
                    }
                }
            }
        }
        // The last pass that runs may free a local, and any pass may write one.
        ProgramStatement::Loop { .. } => {
            let mut regions = Vec::new();
            let Ok(()) =
                try_for_each_statement_child(statement, StatementOrder::Source, |region| {
                    regions.push(region);
                    Ok::<_, std::convert::Infallible>(())
                });
            let mut pass = Some(names.clone());
            for region in regions.into_iter().rev() {
                frees_last(region, calls, &mut pass, freed);
            }
            *names = pass.unwrap_or_default();
        }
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
        ResourceTerm::Completion { handle, .. } => collect_variable_names(handle, read),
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

/// Where a walk of a pass stands on the paths to one point.
#[derive(Clone)]
struct ReadsSoFar {
    /// The names every path assigned.
    assigned: PersistentMap<BindingName, ()>,
    /// The names a pointer may reach that some path has not assigned and no
    /// read has been found for. A read through a pointer takes them all, so a
    /// name is taken once.
    reachable: PersistentMap<BindingName, ()>,
}

impl ReadsSoFar {
    fn read_through_a_pointer(&mut self, read: &mut BTreeSet<BindingName>) {
        for (name, ()) in std::mem::take(&mut self.reachable).iter() {
            crate::instrumentation::record_deterministic_work(1);
            read.insert(name.clone());
        }
    }

    /// The point where the paths of two branches of one statement meet.
    fn joined(self, right: Self, read: &BTreeSet<BindingName>) -> Self {
        let mut reachable = self.reachable.clone();
        for (name, _, on_right) in self.reachable.changed_entries(&right.reachable) {
            if read.contains(name) {
                reachable.remove(name);
            } else if on_right.is_some() {
                reachable.insert(name.clone(), ());
            }
        }
        Self {
            assigned: held_by_both(self.assigned, &right.assigned),
            reachable,
        }
    }
}

/// Whether evaluating `expression` may load a pointer from memory.
fn loads_a_pointer(expression: &ProgramExpression) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    match expression {
        ProgramExpression::Load(_) | ProgramExpression::Index(..) => true,
        ProgramExpression::TypedLoad { value_type, .. } if value_type.is_pointer() => true,
        _ => crate::kernel::program_expression::any_child(expression, loads_a_pointer),
    }
}

/// Add to `read` the reads `statement` makes of a local not yet assigned, and
/// move `reads` past it. `None` is a point no path reaches.
fn reads_before_assignment(
    statement: &ProgramStatement,
    names: &BTreeSet<BindingName>,
    calls: &CallsThatFree<'_>,
    reads: &mut Option<ReadsSoFar>,
    read: &mut BTreeSet<BindingName>,
) {
    crate::instrumentation::record_deterministic_work(1);
    let Some(before) = reads else {
        return;
    };
    // A loop's test runs at the head, before the pass, wherever it is listed.
    let at_head = matches!(statement, ProgramStatement::LoopTest { .. });
    let mut through_a_pointer = false;
    visit_direct_expressions(statement, IndirectCallees::Include, &mut |expression| {
        let mut found = BTreeSet::new();
        collect_variable_names(expression, &mut found);
        read.extend(found.into_iter().filter(|name| {
            names.contains(name) && (at_head || !before.assigned.contains_key(name))
        }));
        through_a_pointer = through_a_pointer || loads_a_pointer(expression);
    });
    if through_a_pointer {
        before.read_through_a_pointer(read);
    }
    match statement {
        ProgramStatement::Assign { name, .. }
        | ProgramStatement::HeapAllocate { target: name, .. } => {
            if names.contains(name) {
                before.assigned.insert(name.clone(), ());
                before.reachable.remove(name);
            }
        }
        ProgramStatement::Seq(items) => {
            for item in items.iter() {
                reads_before_assignment(item, names, calls, reads, read);
            }
        }
        ProgramStatement::If {
            then_branch,
            else_branch,
            ..
        } => {
            let mut otherwise = Some(before.clone());
            reads_before_assignment(then_branch, names, calls, reads, read);
            reads_before_assignment(else_branch, names, calls, &mut otherwise, read);
            *reads = match (reads.take(), otherwise) {
                (Some(left), Some(right)) => Some(left.joined(right, read)),
                (one, other) => one.or(other),
            };
        }
        ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::Return(_)
        | ProgramStatement::Throw(_)
        | ProgramStatement::ThrowOpaque(_) => *reads = None,
        ProgramStatement::Call {
            function_name,
            arguments,
            callee: None,
            ..
        }
        | ProgramStatement::CallResult {
            function_name,
            arguments,
            callee: None,
            ..
        } => match calls.arguments(function_name, arguments).1 {
            Reached::Any => before.read_through_a_pointer(read),
            // The argument itself names the local, so it was read above.
            Reached::Only(_) => {}
        },
        ProgramStatement::Skip
        | ProgramStatement::Declare { .. }
        | ProgramStatement::Assert { .. }
        | ProgramStatement::LoopTest { .. }
        | ProgramStatement::StepValue { .. }
        | ProgramStatement::HeapFree { .. }
        | ProgramStatement::Store { .. }
        | ProgramStatement::TypedStore { .. }
        | ProgramStatement::EndAutomaticLifetimes { .. } => {}
        // The loop may run no pass, so nothing its passes assign is assigned
        // after it.
        ProgramStatement::Loop { .. } => for_each_statement_child(statement, |region| {
            let mut pass = Some(before.clone());
            reads_before_assignment(region, names, calls, &mut pass, read);
            if let Some(pass) = pass {
                *before = before.clone().joined(pass, read);
            }
        }),
        // What these assign may not be assigned after them, and they may read
        // any local whose address is taken.
        _ => {
            before.read_through_a_pointer(read);
            for_each_statement_child(statement, |child| {
                reads_before_assignment(child, names, calls, &mut Some(before.clone()), read);
            });
        }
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

/// `state` as the paths after a loop may use it. A loop's exit keeps few of
/// the facts its body proved. A pointer that one of them states equal to a
/// freed one is recorded as freed, since later uses can't ask that fact.
pub(super) fn with_equal_pointers_freed(
    mut state: ExecutionState,
    facts: &ExecutionFacts,
    context: Option<&PureFactContext>,
    kept: &PureFactContext,
) -> ExecutionState {
    if state.memory().heap.deallocated_allocations.is_empty() {
        return state;
    }
    let mut equal = BTreeSet::new();
    for fact in facts.fact_iter() {
        crate::instrumentation::record_deterministic_work(1);
        if let Proposition::ConditionIs(condition, true) = fact.proposition() {
            condition.with_written_pointer_equality(|pair| match pair {
                WrittenPointerEquality::Address(pair) => equal.extend(pair.map(Address::clone)),
                WrittenPointerEquality::Pointer(pair) => {
                    equal.extend(pair.map(|pointer| pointer.address().clone()))
                }
                WrittenPointerEquality::Offset(_) => {}
            });
        }
    }
    if equal.is_empty() {
        return state;
    }
    let built = context
        .is_none()
        .then(|| assumptions_with_path_context(kept, facts, &[]));
    let context = context.or(built.as_ref()).expect("the exit's context");
    for pointer in equal {
        // All the caller's pointers share one block, so none is marked.
        if pointer.base != AddressBase::ExternalArgument
            && freed_allocation_at(&state, &pointer, context).is_some()
            && freed_allocation_at(&state, &pointer, kept).is_none()
        {
            state
                .maybe_freed
                .insert(pointer.base.clone(), FreedMark::Freed);
        }
    }
    state
}

/// Why a pass ending in `state` may not return to `head`: it leaves freed a
/// local that a pass may read before assigning it. A local whose value at the
/// head is marked already may end the pass freed for the same reasons.
///
/// Nor may a pass that frees a block it did not make, if the body may read a
/// local whose block the loop held at entry and is not known to hold now.
pub(super) fn freed_local_read_next_pass(
    head: &LoopHead,
    state: &ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Option<String> {
    let name = head
        .body
        .locals
        .differing_names(&state.locals)
        .find(|name| {
            // A local the head has no value for cannot be read before it is
            // assigned, whatever the last pass left in it.
            let Some(value) = head.body.locals.get(name) else {
                return false;
            };
            !head.overwritten.contains_key(*name)
                && local_freed_mark(state, name, assumptions).is_some_and(|mark| {
                    let at_head = value
                        .pointer()
                        .and_then(|pointer| head.body.maybe_freed.get(&pointer.address().base));
                    at_head.is_none_or(|at_head| {
                        FreedMark::either(Some(at_head.clone()), mark) != *at_head
                    })
                })
        })
        .or_else(|| read_local_left_unheld(head, state, definitions, assumptions));
    let name = name?;
    Some(format!(
        "the next pass of the loop may read the local `{name}`, which this pass leaves pointing into a freed allocation"
    ))
}

/// Whether running `statement` may free a block the pass did not just make.
pub(super) fn may_free_a_block(statement: &ProgramStatement, calls: &CallsThatFree<'_>) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    match statement {
        ProgramStatement::HeapFree { .. } | ProgramStatement::CallConstruct { .. } => true,
        ProgramStatement::Call { .. } | ProgramStatement::CallResult { .. } => {
            calls.call_may_free(statement)
        }
        _ => any_statement_child(statement, |child| may_free_a_block(child, calls)),
    }
}

/// The most locals of one loop for which it is asked which block they name when
/// they are not null. The rest count as unknown.
const MOST_LOCALS_ASKED_UNLESS_NULL: usize = 16;

/// Pointer locals that a pass may find as an earlier one left them, with the
/// block of each one's value at the head.
#[derive(Clone, Debug, Default)]
pub(super) struct UnfollowedLocals {
    /// Nothing the head holds says which block it is, so a free of the block
    /// would not be seen.
    pub(super) unknown: BTreeMap<BindingName, AddressBase>,
    /// The head shows which block it is if it is not null, as `z == 0 or z == h.q`
    /// does. It is the local's until a pass frees a block it did not make.
    pub(super) unless_null: BTreeSet<AddressBase>,
    /// All of these, for a free after the loop.
    pub(super) after: BTreeMap<AddressBase, Address>,
}

impl UnfollowedLocals {
    /// The body frees nothing: only a free after the loop may end a block.
    pub(super) fn only_after_the_loop(&mut self) {
        self.unknown.clear();
        self.unless_null.clear();
    }
}

/// Whether the head no longer knows the value of some pointer local that `body`
/// assigns, or that a pointer may reach.
pub(super) fn forgets_a_pointer(
    head: &ExecutionState,
    body: &ProgramStatement,
    escaped: &BTreeSet<BindingName>,
) -> bool {
    let mut names = BTreeSet::new();
    collect_loop_modified_locals(body, &mut names);
    names.iter().chain(escaped).any(|name| {
        crate::instrumentation::record_deterministic_work(1);
        let value = head.locals.get(name);
        value.is_some_and(|value| value.pointer().is_some())
    })
}

/// The pointer locals that `body` assigns, or that a pointer may reach, as they
/// are at the start of a pass, `head`. Left out are those that the resources held
/// there show to be null or in a block of theirs: a free of that block is seen in
/// the pass that makes it.
pub(super) fn unfollowed_locals(
    head: &ExecutionState,
    body: &ProgramStatement,
    escaped: &BTreeSet<BindingName>,
    overwritten: &BTreeMap<BindingName, AddressBase>,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> UnfollowedLocals {
    let mut found = UnfollowedLocals::default();
    let mut after = BTreeMap::new();
    let mut names = BTreeSet::new();
    collect_loop_modified_locals(body, &mut names);
    names.extend(escaped.iter().cloned());
    let asked: BTreeMap<_, _> = names
        .into_iter()
        .filter_map(|name| {
            crate::instrumentation::record_deterministic_work(1);
            let pointer = head.locals.get(&name)?.pointer()?.clone();
            Some((name, pointer))
        })
        .collect();
    if asked.is_empty() {
        return found;
    }
    let held = || head.resources().facts().iter().filter(|fact| fact.is_own());
    let known =
        crate::kernel::functions::with_fold_facts(assumptions.clone(), held(), definitions, head);
    let shown = |pointers, known: &PureFactContext| {
        crate::kernel::functions::pointers_shown_held(pointers, held(), definitions, head, known)
    };
    let sure = shown(asked.values().cloned().collect(), &known);
    let mut cases_asked = 0;
    for (name, pointer) in asked {
        if sure.contains(pointer.address()) {
            continue;
        }
        let block = pointer.address().base.clone();
        after.insert(block.clone(), pointer.address().clone());
        // Each name is asked alone, since another may be null, and each such
        // question reads all that is held, so only some are asked.
        let mut unless_null = false;
        if known.has_disjunction_facts()
            && !overwritten.contains_key(&name)
            && cases_asked < MOST_LOCALS_ASKED_UNLESS_NULL
        {
            cases_asked += 1;
            let null = crate::kernel::eval::operators::pointer_is_null_condition(
                pointer.address().clone(),
            );
            let known = known
                .clone()
                .assume_proposition(Proposition::condition_is(null, false));
            unless_null = !shown(vec![pointer], &known).is_empty();
        }
        if unless_null {
            found.unless_null.insert(block);
        } else {
            found.unknown.insert(name, block);
        }
    }
    found.after = after;
    found
}

/// Whether the local `name` may still hold at `state` what the head had in it, a
/// pointer into `block`.
fn may_still_hold(state: &ExecutionState, name: &BindingName, block: &AddressBase) -> bool {
    let Some(pointer) = state.locals.get(name).and_then(|value| value.pointer()) else {
        return false;
    };
    let now = &pointer.address().base;
    now == block
        || state
            .values_joined_in(now, &|_, _| false)
            .is_none_or(|joined| joined.iter().any(|value| value.base == *block))
}

/// Those of `names` that `state`, the end of a pass, leaves pointing into a
/// block that a resource the pass gave back owns. The next head knows neither
/// value, so no later pass can tell that the block it frees is the local's.
fn locals_left_in_a_given_block<'a>(
    head: &LoopHead,
    names: impl Iterator<Item = &'a BindingName>,
    state: &ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Vec<&'a BindingName> {
    let mut asked = Vec::new();
    let mut unlimited = Vec::new();
    for name in names {
        crate::instrumentation::record_deterministic_work(1);
        let Some(pointer) = state.locals.get(name).and_then(|value| value.pointer()) else {
            continue;
        };
        let address = pointer.address();
        if address.shared().is_null()
            || head.body.locals.binding(name) == state.locals.binding(name)
        {
            continue;
        }
        // Where branches joined, it is one of the pointers they left.
        let Some(joined) = state.values_joined_in(&address.base, &|_, _| false) else {
            unlimited.push(name);
            continue;
        };
        for address in std::iter::once(address.clone()).chain(joined) {
            // An interior pointer is into the block that its base starts.
            if address.base != AddressBase::ExternalArgument {
                asked.push((address.with_offset(AddressOffset::constant(0)), name));
            }
            asked.push((address, name));
        }
    }
    if asked.is_empty() {
        return unlimited;
    }
    let held = state
        .resources()
        .facts_added_since(head.body.resources())
        .into_iter()
        .filter(|fact| fact.allocation_size().is_none())
        .collect::<Vec<_>>();
    if held.is_empty() {
        return unlimited;
    }
    let known = crate::kernel::functions::with_fold_facts(
        assumptions.clone(),
        held.iter().copied(),
        definitions,
        state,
    );
    let unheld =
        crate::kernel::functions::starts_not_held(asked.clone(), held, definitions, state, &known);
    let mut unheld = unheld.iter().peekable();
    asked
        .into_iter()
        .filter(|asked| unheld.next_if(|unheld| *unheld == asked).is_none())
        .map(|(_, name)| name)
        .chain(unlimited)
        .collect()
}

fn read_local_left_unheld<'a>(
    head: &'a LoopHead,
    state: &ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Option<&'a BindingName> {
    let before = head.body.memory();
    if head.read.is_empty() || state.memory().frees_only_blocks_made_since(before) {
        return None;
    }
    // A pass holds only what the loop declares. What the function keeps beside
    // the loop is in the head's own state, unchanged since the entry.
    let (entered, top) = (head.entry.resources(), head.top.resources());
    let (body, now) = (head.body.resources(), state.resources());
    let mut given = entered.facts_added_since(top);
    let taken = body.facts_added_since(now).into_iter();
    given.extend(taken.filter(|fact| entered.contains_exact_representation(fact)));
    let mut held = now.facts_added_since(body);
    let kept = top.facts_added_since(entered).into_iter();
    held.extend(kept.filter(|fact| now.contains_exact_representation(fact)));
    let mut after = state.clone();
    after.note_possibly_freed(blocks_not_held_since_entry(
        head,
        (given, held),
        definitions,
        state,
        assumptions,
    ));
    head.read.iter().find(|name| {
        crate::instrumentation::record_deterministic_work(1);
        !head.overwritten.contains_key(*name)
            && local_freed_mark(&after, name, assumptions).is_some()
            && local_freed_mark(&head.body, name, assumptions).is_none()
    })
}

/// The blocks held where a loop was entered that its head does not show held. A
/// pass that frees a block it was given may free one of them, and the head's
/// names for its blocks do not say which. The first such free in a pass marks
/// them all.
#[derive(Clone, Debug)]
pub(in crate::kernel) struct HeldBeforeLoop {
    /// The memory a pass starts with: a block made since is the pass's own.
    pub(in crate::kernel) start: SymbolicMemory,
    pub(in crate::kernel) blocks: std::sync::Arc<Vec<(Address, AllocationSize)>>,
    /// The head's values that may point into one of them, or into a block that
    /// only a case of the invariants names.
    pub(in crate::kernel) values: std::sync::Arc<BTreeSet<AddressBase>>,
    /// Those of the loop around this one.
    pub(in crate::kernel) outer: Option<std::sync::Arc<Self>>,
}

/// What a pass of `head` starts with for [`HeldBeforeLoop`]. One lookup for each
/// block the loop takes and each of its unfollowed locals.
pub(super) fn held_before_loop(
    head: &LoopHead,
    definitions: &[CompositeResourceDefinition],
    known_at_head: &PureFactContext,
) -> Option<std::sync::Arc<HeldBeforeLoop>> {
    let entered = head.entry.resources();
    let held: Vec<_> = head.body.resources().facts().iter().collect();
    let mut given = entered.facts_added_since(head.top.resources());
    given.extend(
        held.iter()
            .copied()
            .filter(|fact| entered.contains_exact_representation(fact)),
    );
    let blocks =
        blocks_not_held_since_entry(head, (given, held), definitions, &head.body, known_at_head);
    let outer = head.entry.held_before_loop.clone();
    let mut values = head.unfollowed.unless_null.clone();
    if blocks.is_empty() && head.unfollowed.after.is_empty() {
        return outer;
    }
    values.extend(head.unfollowed.unknown.values().cloned());
    Some(std::sync::Arc::new(HeldBeforeLoop {
        start: head.body.memory().clone(),
        blocks: blocks.into(),
        values: values.into(),
        outer,
    }))
}

impl LoopHead {
    /// Whether a pass starts with `held` for this loop itself.
    pub(super) fn starts_with(&self, held: &std::sync::Arc<HeldBeforeLoop>) -> bool {
        let is = |other: &Option<std::sync::Arc<HeldBeforeLoop>>| {
            other
                .as_ref()
                .is_some_and(|other| std::sync::Arc::ptr_eq(other, held))
        };
        is(&self.body.held_before_loop) && !is(&self.entry.held_before_loop)
    }
}

/// The keys of `pointers`, without those that `facts` show to be null. Each is
/// one indexed question, and only some are asked.
pub(super) fn not_shown_null(
    pointers: &BTreeMap<AddressBase, Address>,
    facts: &PureFactContext,
) -> BTreeSet<AddressBase> {
    let mut left: BTreeSet<_> = pointers.keys().cloned().collect();
    for (block, pointer) in pointers.iter().take(MOST_LOCALS_ASKED_UNLESS_NULL) {
        crate::instrumentation::record_deterministic_work(1);
        // The guard may leave one case of an invariant such as `z == 0 or z == p`.
        let null = crate::kernel::eval::operators::pointer_is_null_condition(pointer.clone());
        let otherwise = facts
            .clone()
            .assume_proposition(Proposition::condition_is(null, false));
        if otherwise.is_inconsistent() {
            left.remove(block);
        }
    }
    left
}

/// What the code after the loop of `head` starts with, on a way out that freed
/// none of the blocks the loop took: a pointer that the passes may have changed
/// may name any of them, unless `at_exit` shows it null. `around` is what the
/// loop around it has left.
pub(super) fn held_after_loop(
    head: &LoopHead,
    around: Option<std::sync::Arc<HeldBeforeLoop>>,
    at_exit: &PureFactContext,
) -> Option<std::sync::Arc<HeldBeforeLoop>> {
    let held = head.body.held_before_loop.as_ref()?;
    let values = not_shown_null(&head.unfollowed.after, at_exit);
    Some(std::sync::Arc::new(HeldBeforeLoop {
        start: held.start.clone(),
        blocks: held.blocks.clone(),
        values: values.into(),
        outer: around,
    }))
}

/// What the passes of a loop leave in the locals of its head, each named by the
/// block of its value there.
#[derive(Clone, Debug, Default)]
pub struct LocalsLeftFreed {
    /// The overwritten locals that a pass leaves freed.
    freed: BTreeMap<AddressBase, FreedMark>,
    /// The unfollowed ones that a pass leaves in a block another may free.
    left: BTreeSet<AddressBase>,
    /// Those that a pass which freed a block may end with as it found them.
    kept: BTreeSet<AddressBase>,
}

impl LocalsLeftFreed {
    /// Add the locals of `head` that a pass ending in `state` leaves freed, or
    /// where a free in another pass may reach them.
    pub(in crate::kernel) fn note_pass(
        &mut self,
        head: &LoopHead,
        state: &ExecutionState,
        definitions: &[CompositeResourceDefinition],
        assumptions: &PureFactContext,
    ) {
        self.note_freed(head, state, assumptions);
        let names = head.unfollowed.unknown.keys();
        for name in locals_left_in_a_given_block(head, names, state, definitions, assumptions) {
            self.left.insert(head.unfollowed.unknown[name].clone());
        }
        if !state
            .memory()
            .frees_only_blocks_made_since(head.body.memory())
        {
            let kept = head.unfollowed.unknown.iter().filter(|(name, block)| {
                crate::instrumentation::record_deterministic_work(1);
                may_still_hold(state, name, block)
            });
            self.kept.extend(kept.map(|(_, block)| block.clone()));
        }
    }

    fn note_freed(
        &mut self,
        head: &LoopHead,
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) {
        for (name, block) in &head.overwritten {
            if let Some(mark) = local_freed_mark(state, name, assumptions) {
                let mark = FreedMark::either(self.freed.remove(block), mark);
                self.freed.insert(block.clone(), mark);
            }
        }
    }
}

/// What the marks of a head's overwritten locals become once every pass is
/// checked: `None` for a value that no pass, nor the way in, left freed.
#[derive(Clone, Debug, Default)]
pub(super) struct SettledMarks {
    marks: BTreeMap<AddressBase, Option<FreedMark>>,
    /// The values that a free in one more pass may have ended.
    left: BTreeSet<AddressBase>,
}

impl SettledMarks {
    /// `mark` with the settled heads it names replaced by what they became.
    fn settle(&self, mark: &FreedMark) -> Option<FreedMark> {
        let FreedMark::OnlyIf(heads) = mark else {
            return Some(mark.clone());
        };
        let mut result = None;
        for head in heads.iter() {
            let became = match self.marks.get(head) {
                Some(settled) => settled.clone(),
                None => Some(FreedMark::of_head(head)),
            };
            if let Some(became) = became {
                result = Some(FreedMark::either(result, became));
            }
        }
        result
    }

    /// Settle the marks `state` got inside the loop of `head`.
    pub(super) fn apply(&self, head: &LoopHead, state: &mut ExecutionState) {
        // A `break` leaves a pass that may have freed a block.
        if !self.left.is_empty()
            && !state
                .memory()
                .frees_only_blocks_made_since(head.body.memory())
        {
            for block in &self.left {
                state.maybe_freed.insert(block.clone(), FreedMark::Freed);
            }
        }
        if self.marks.is_empty() {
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
        for (block, mark) in &self.marks {
            if *mark == Some(FreedMark::Freed) {
                state.maybe_freed.insert(block.clone(), FreedMark::Freed);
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
    passes: impl Iterator<Item = &'a LocalsLeftFreed>,
    entry: &ExecutionState,
    assumptions: &PureFactContext,
) {
    let mut supported = LocalsLeftFreed::default();
    supported.note_freed(head, entry, assumptions);
    // The way in leaves a local in a block, as a pass may.
    if let Some(before) = &head.body.held_before_loop {
        supported.left.extend(before.values.iter().cloned());
    }
    for pass in passes {
        for (block, mark) in &pass.freed {
            let mark = FreedMark::either(supported.freed.remove(block), mark.clone());
            supported.freed.insert(block.clone(), mark);
        }
        supported.left.extend(pass.left.iter().cloned());
        supported.kept.extend(pass.kept.iter().cloned());
    }
    // One pass leaves the local in a block, and another frees that one and
    // leaves the local.
    for block in supported.left.intersection(&supported.kept) {
        supported.freed.insert(block.clone(), FreedMark::Freed);
    }
    let blocks = std::mem::take(&mut head.overwritten);
    let mut settled = SettledMarks {
        marks: blocks.into_values().map(|block| (block, None)).collect(),
        left: supported.left,
    };
    let mut dependents: BTreeMap<&AddressBase, Vec<&AddressBase>> = BTreeMap::new();
    for (block, mark) in &supported.freed {
        if let FreedMark::OnlyIf(heads) = mark {
            for on in heads.iter().filter(|on| *on != block) {
                dependents.entry(on).or_default().push(block);
            }
        }
    }
    let mut open = supported.freed.keys().collect::<Vec<_>>();
    while let Some(block) = open.pop() {
        crate::instrumentation::record_deterministic_work(1);
        let became = settled.settle(&supported.freed[block]);
        if settled.marks.get(block) != Some(&became) {
            settled.marks.insert(block.clone(), became);
            open.extend(dependents.get(block).into_iter().flatten());
        }
    }
    for state in [&mut head.top, &mut head.guard] {
        for (block, mark) in &settled.marks {
            match mark {
                Some(mark) => state.maybe_freed.insert(block.clone(), mark.clone()),
                None => state.maybe_freed.remove(block),
            };
        }
    }
    head.settled_marks = settled;
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/overwritten_locals.rs");
}
