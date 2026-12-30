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
        | ProgramStatement::DeclareStatic { .. }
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
        | ProgramStatement::DeclareStatic { .. }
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

/// The pointers that `facts` state equal to another.
fn pointers_stated_equal<'a>(facts: impl Iterator<Item = &'a Proposition>) -> BTreeSet<Address> {
    let mut equal = BTreeSet::new();
    for fact in facts {
        crate::instrumentation::record_deterministic_work(1);
        if let Proposition::ConditionIs(condition, true) = fact {
            condition.with_written_pointer_equality(|pair| match pair {
                WrittenPointerEquality::Address(pair) => equal.extend(pair.map(Address::clone)),
                WrittenPointerEquality::Pointer(pair) => {
                    equal.extend(pair.map(|pointer| pointer.address().clone()))
                }
                WrittenPointerEquality::Offset(_) => {}
            });
        }
    }
    equal
}

/// The pointers that only `arm`'s own facts show to be freed, where it joins another
/// arm that `start` led to, each with the size of the block. The join keeps none of
/// those facts. Reads what the arm added to the facts at `root`, if it freed anything.
pub(in crate::kernel) fn pointers_only_an_arm_knows_freed(
    start: &ExecutionState,
    arm: &ExecutionState,
    facts: &crate::kernel::proof::PureFactStore,
    root: &crate::kernel::proof::PureFactStore,
) -> Vec<(Address, Option<AllocationSize>)> {
    let memory = arm.memory();
    if memory.blocks_freed_since(start.memory()).next().is_none() {
        return Vec::new();
    }
    let added = facts.introduced_since(root).unwrap_or_default();
    pointers_stated_equal(added.iter())
        .into_iter()
        .filter_map(|pointer| {
            let block = freed_allocation_at(arm, &pointer, facts.assumptions())?;
            let known = freed_allocation_at(arm, &pointer, root.assumptions()).is_some();
            let size = || memory.heap.deallocated_allocations.get(&block).cloned();
            (!known).then(|| (pointer, size().flatten()))
        })
        .collect()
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
    let equal = pointers_stated_equal(facts.fact_iter().map(|fact| fact.proposition()));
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
        .or_else(|| read_local_left_unheld(head, state, definitions, assumptions))?;
    Some(format!(
        "the next pass of the loop may read the local `{name}`, which this pass leaves pointing into a freed allocation"
    ))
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

/// The overwritten locals of a loop's head that its passes leave freed.
#[derive(Clone, Debug, Default)]
pub struct LocalsLeftFreed(BTreeMap<AddressBase, FreedMark>);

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
    }
}

/// What the marks of a head's overwritten locals become once every pass is
/// checked: `None` for a value that no pass, nor the way in, left freed.
#[derive(Clone, Debug, Default)]
pub(super) struct SettledMarks(BTreeMap<AddressBase, Option<FreedMark>>);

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

    /// Settle the marks `state` got inside the loop of `head`.
    pub(super) fn apply(&self, head: &LoopHead, state: &mut ExecutionState) {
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
    passes: impl Iterator<Item = &'a LocalsLeftFreed>,
    entry: &ExecutionState,
    assumptions: &PureFactContext,
) {
    let mut supported = LocalsLeftFreed::default();
    supported.note_pass(head, entry, assumptions);
    for (block, mark) in passes.flat_map(|pass| &pass.0) {
        let mark = FreedMark::either(supported.0.remove(block), mark.clone());
        supported.0.insert(block.clone(), mark);
    }
    let blocks = std::mem::take(&mut head.overwritten);
    let mut settled = SettledMarks(blocks.into_values().map(|block| (block, None)).collect());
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
    }
    head.settled_marks = settled;
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/overwritten_locals.rs");
}
