//! TRIAL ONLY: a use of a pointer Click lost track of needs a reason.
use super::*;
use crate::kernel::{MachineBinaryOp, OffsetView};
use crate::kernel::primitives::{MemoryDerivation, ProgramPoint};
use crate::kernel::program_point::ProgramPointId;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

type Origin = Rc<(ExecutionState, PureFactContext)>;
thread_local! {
    static MERGED: RefCell<BTreeMap<AddressBase, Vec<(Address, Option<Origin>, bool)>>> = const { RefCell::new(BTreeMap::new()) };
    static PASSES: RefCell<BTreeMap<ProgramPointId, Vec<Origin>>> = const { RefCell::new(BTreeMap::new()) };
    /// What became of a finished loop's unknown values: freed or not.
    static SETTLED: RefCell<BTreeMap<AddressBase, bool>> = const { RefCell::new(BTreeMap::new()) };
    /// Points visited, steps read, most steps at one point, undecided stores, steps a member kept the cell past, deepest.
    static WORK: Cell<[usize; 6]> = const { Cell::new([0; 6]) };
    /// What a `memcpy` copied: to, from, how many bytes, and the state before.
    static COPIES: RefCell<BTreeMap<Variable, Rc<(Address, Address, i64, ExecutionState)>>> = const { RefCell::new(BTreeMap::new()) };
    /// The cells a pass read at each head still being checked.
    static PENDING: RefCell<BTreeMap<ProgramPointId, BTreeSet<Address>>> = const { RefCell::new(BTreeMap::new()) };
    /// What a loop's measure reads at its head.
    static MEASURED: RefCell<BTreeMap<ProgramPointId, BTreeSet<Variable>>> = const { RefCell::new(BTreeMap::new()) };
    /// What every pass knows at each head.
    static HEAD_FACTS: RefCell<BTreeMap<ProgramPointId, Rc<Vec<Proposition>>>> = const { RefCell::new(BTreeMap::new()) };
    static ENTERED: RefCell<BTreeMap<ProgramPointId, u64>> = const { RefCell::new(BTreeMap::new()) };
    static BUSY: Cell<bool> = const { Cell::new(false) };
}
pub(in crate::kernel) fn on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("TRIAL").is_some())
}
pub(in crate::kernel) fn settled(blocks: impl Iterator<Item = (AddressBase, bool)>) {
    if on() {
        SETTLED.with(|all| all.borrow_mut().extend(blocks));
    }
}
/// Whether an earlier state's mark of `pointer` was lifted when its loop ended.
fn lifted(state: &ExecutionState, pointer: &Address) -> bool {
    use crate::kernel::loops::FreedMark;
    let Some(FreedMark::OnlyIf(heads)) = state.maybe_freed.get(&pointer.base) else { return false };
    SETTLED.with(|all| heads.iter().all(|head| all.borrow().get(head) == Some(&false)))
}
pub(in crate::kernel) fn copied(call: Variable, to: &Address, from: &Address, bytes: i64, before: &ExecutionState) {
    if on() && bytes >= 8 {
        COPIES.with(|all| all.borrow_mut().insert(call, Rc::new((to.clone(), from.clone(), bytes, before.clone()))));
    }
}
pub(in crate::kernel) fn busy() -> bool {
    BUSY.with(Cell::get)
}
pub(in crate::kernel) fn flag(state: &mut ExecutionState) {
    if on() {
        state.once_stale_cells.insert(Address::null(), ());
    }
}
pub(in crate::kernel) fn flagged(state: &ExecutionState) -> bool {
    static ALL: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    on() && (*ALL.get_or_init(|| std::env::var_os("TRIALALL").is_some()) || state.once_stale_cells.contains_key(&Address::null()))
}
pub(in crate::kernel) fn origin(state: &ExecutionState, facts: &PureFactContext) -> Origin {
    Rc::new((state.clone(), facts.clone()))
}
/// `name` holds one of `sources`.
pub(in crate::kernel) fn merged(name: &ProgramValue, sources: Vec<(ProgramValue, Option<Origin>)>) {
    if !on() {
        return;
    }
    let Some(name) = name.pointer() else { return };
    let sources = sources
        .into_iter()
        .filter_map(|(value, at)| Some((value.pointer()?.address().clone(), at, false)))
        .collect();
    MERGED.with(|all| all.borrow_mut().insert(name.address().base.clone(), sources));
}
/// The arms' facts for the values of locals merged at this join.
pub(in crate::kernel) fn arms_learned(joined: &ExecutionState, arms: [&ExecutionState; 2], facts: [&PureFactContext; 2]) {
    if !on() {
        return;
    }
    MERGED.with(|all| {
        let mut all = all.borrow_mut();
        for (_, value) in joined.locals.object_values() {
            if let Some(pointer) = value.native().pointer()
                && let Some(sources) = all.get_mut(&pointer.address().base)
                && sources.len() == 2
                && sources.iter().all(|(_, at, pass)| !pass && at.as_ref().is_some_and(|at| at.1.pure_facts().is_empty()))
            {
                for (index, source) in sources.iter_mut().enumerate() {
                    source.1 = Some(origin(arms[index], facts[index]));
                }
            }
        }
    });
}
pub(in crate::kernel) fn pass_ended(heads: [&ExecutionState; 3], end: &ExecutionState, facts: &PureFactContext) {
    if !on() {
        return;
    }
    let at = origin(end, facts);
    let ids = heads.iter().filter_map(|head| head.program_point_id()).collect::<BTreeSet<_>>();
    PASSES.with(|all| {
        for id in ids {
            all.borrow_mut().entry(id).or_default().push(at.clone());
        }
    });
    MERGED.with(|all| {
        let mut all = all.borrow_mut();
        for (name, value) in heads[0].locals.object_values() {
            let value = value.native();
            if let Some(pointer) = value.pointer()
                && let Some(sources) = all.get_mut(&pointer.address().base)
                && let Some(last) = end.locals.get(name)
                && let Some(last) = last.native().pointer()
                && !sources.iter().any(|(source, _, _)| source == last.address())
            {
                sources.push((last.address().clone(), Some(at.clone()), true));
            }
        }
    });
}
pub(in crate::kernel) fn entered(head: &ExecutionState, first_variable: u64) {
    if on() && let Some(id) = head.program_point_id() {
        ENTERED.with(|all| { all.borrow_mut().insert(id, first_variable); });
    }
}
/// `measure` mentions what the loop's `decreases` reads at `head`. Every pass
/// owes a smaller one, so no later pass has the same value of its variable.
pub(in crate::kernel) fn measured(head: &ExecutionState, measure: &Proposition) {
    if !on() { return; }
    let Some(id) = head.program_point_id() else { return };
    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_proposition_bitvector_variables(measure, &mut variables);
    let text = format!("{measure:?}");
    if std::env::var_os("TRIALDBG").is_some() { eprintln!("DBGM {variables:?} {text}"); }
    if !["Application", "Algebraic", "Load", "Model", "Field"].iter().any(|part| text.contains(part)) {
        MEASURED.with(|all| { all.borrow_mut().insert(id, variables); });
    }
}
pub(in crate::kernel) fn head_facts(heads: [&ExecutionState; 3], facts: &[Proposition]) {
    if !on() { return; }
    let facts = Rc::new(facts.to_vec());
    for head in heads {
        if let Some(id) = head.program_point_id() {
            HEAD_FACTS.with(|all| { all.borrow_mut().insert(id, facts.clone()); });
        }
    }
}
fn varies(first: u64, variable: Variable) -> bool {
    (first..ExecutionBudget::KERNEL_VARIABLE_CEILING).contains(&variable.0) || LOAD_VARIABLE_RANGE.contains(&variable.0)
}
/// Whether `base` may be another block in another pass.
fn base_varies(first: u64, base: &AddressBase) -> bool {
    match base {
        AddressBase::Symbolic(variable) | AddressBase::ExternalObject(variable) => varies(first, *variable),
        AddressBase::Load(load) => !load.point().is_entry_read() && !load.point().is_cell_version_at_function_entry(),
        AddressBase::SliceData(_) | AddressBase::PureFunctionApplication(_) => true,
        _ => false,
    }
}
/// `cell` as another pass names it, and whether that differs.
fn in_another_pass(first: u64, cell: &Address) -> (Address, bool, Vec<(Variable, KernelTerm)>) {
    let mut renamed = Vec::new();
    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_pointer_offset_bitvector_variables(&cell.offset, &mut variables);
    let mut other = cell.clone();
    let mut differs = base_varies(first, &cell.base);
    // The next pass may hold any pointer there, this pass's other ones too.
    if differs {
        other = Address::new(AddressBase::Symbolic(Variable(5_899_999_999)), AddressOffset::constant(0));
        return (other, true, renamed);
    }
    for (at, variable) in variables.into_iter().filter(|variable| varies(first, *variable)).enumerate() {
        differs = true;
        let name = KernelTerm::variable(crate::kernel::KernelType::Program(crate::kernel::MachineIntegerType::Int32.program_type()), Variable(5_900_000_000 + at as u64));
        other = crate::kernel::reasoning::substitute_bitvector_variable_in_pointer(&other, variable, &name);
        renamed.push((variable, name));
    }
    (other, differs, renamed)
}
/// `facts` with what every pass knows at the head, said of another pass.
fn with_head_facts(first: u64, ids: &BTreeSet<ProgramPointId>, renamed: &[(Variable, KernelTerm)], facts: &PureFactContext) -> PureFactContext {
    let known = HEAD_FACTS.with(|all| ids.iter().find_map(|id| all.borrow().get(id).cloned()));
    let mut facts = facts.clone();
    for fact in known.iter().flat_map(|known| known.iter()) {
        let mut variables = BTreeSet::new();
        crate::kernel::reasoning::collect_proposition_bitvector_variables(fact, &mut variables);
        variables.retain(|variable| varies(first, *variable));
        // What it says of memory was read in this pass.
        if variables.is_empty() || !variables.iter().all(|variable| renamed.iter().any(|(from, _)| from == variable)) || format!("{fact:?}").contains("Load") {
            continue;
        }
        let said = renamed.iter().fold(fact.clone(), |fact, (from, to)| crate::kernel::reasoning::substitute_bitvector_variable_in_proposition(&fact, *from, to));
        if std::env::var_os("TRIALDBG").is_some() { eprintln!("DBGH {said:?}"); }
        facts = facts.assume_proposition(said);
    }
    facts
}
/// Whether `cell` is another cell in every later pass: its index is one value
/// plus a constant, and that value is all that changes in the loop's measure.
fn visited_once(first: u64, ids: &BTreeSet<ProgramPointId>, cell: &Address) -> bool {
    let measured = MEASURED.with(|all| ids.iter().find_map(|id| all.borrow().get(id).cloned())).unwrap_or_default();
    let mut measured = measured.into_iter().filter(|variable| varies(first, *variable));
    let (Some(measured), None) = (measured.next(), measured.next()) else { return false };
    let mut open = vec![cell.offset.clone()];
    let mut found = 0;
    while let Some(part) = open.pop() {
        let index = match part.view() {
            OffsetView::Add(left, right) => { open.extend([left.clone(), right.clone()]); continue }
            OffsetView::Int32Scaled { index, byte_width } if byte_width.abs() >= 8 => index_and_constant(index.operand_view()).0.variable() == Some(&measured),
            OffsetView::Int64Scaled { index, byte_width, .. } if byte_width.abs() >= 8 => index_and_constant(index.operand_view()).0.variable() == Some(&measured),
            _ => false,
        };
        let mut variables = BTreeSet::new();
        crate::kernel::reasoning::collect_pointer_offset_bitvector_variables(&part, &mut variables);
        if index { found += 1 } else if variables.iter().any(|variable| varies(first, *variable)) { return false }
    }
    found == 1
}
fn cells_apart(left: &Address, other: &Address, facts: &PureFactContext) -> bool {
    let constant = |cell: &Address| match cell.offset.view() { OffsetView::Constant(at) => Some(at), _ => None };
    neighbours_apart(left, other)
        || crate::kernel::reasoning::memory_resolution::pointers_proven_distinct_for_memory_resolution(left, other, facts)
        || left.base == other.base && matches!((constant(left), constant(other)), (Some(left), Some(other)) if (left - other).abs() >= 8)
}
/// The cells the pass from `head` to `end` wrote, and the ranges a call may
/// have written whose cells are not listed. `None` when that is not known. A
/// named object of this function is left out: only its own name reaches it.
fn cells_written(head: &ExecutionState, end: &ExecutionState) -> Option<(BTreeSet<Address>, Vec<MemoryRange>)> {
    let writes = crate::kernel::RecordedWrites::between(head.path_link(), end.path_link())?;
    let (mut cells, mut ranges) = (BTreeSet::new(), Vec::new());
    let mut add = |cell: Address| {
        crate::instrumentation::record_deterministic_work(1);
        if !cell.base.is_local_block() {
            cells.insert(cell);
        }
    };
    writes.accesses.iter().for_each(|(cell, _)| add(cell.clone()));
    for (range, _) in &writes.ranges {
        match range.constant_byte_count().filter(|bytes| *bytes <= 512) {
            Some(bytes) => (0..i64::from(bytes) / 8).for_each(|at| add(shifted(&range.start_pointer(), 8 * at))),
            None => ranges.push(range.clone()),
        }
    }
    writes.ended.iter().filter_map(|(range, _)| Some(range.base().as_loaded_value()?.defining_address)).for_each(add);
    Some((cells, ranges))
}
/// Whether the next pass may use a cell this one leaves freed.
pub(in crate::kernel) fn next_pass_uses_freed(heads: [&ExecutionState; 3], end: &ExecutionState, facts: &PureFactContext) -> bool {
    if !flagged(end) {
        return false;
    }
    let ids = heads.iter().filter_map(|head| head.program_point_id()).collect::<BTreeSet<_>>();
    let pending = || PENDING.with(|all| ids.iter().filter_map(|id| all.borrow().get(id).cloned()).flatten().collect::<BTreeSet<_>>());
    let mut read = pending();
    if read.is_empty() {
        return false;
    }
    let first = ENTERED.with(|all| ids.iter().filter_map(|id| all.borrow().get(id).copied()).min()).unwrap_or(0);
    let facts = &facts.clone();
    let left_freed = |cell: &Address| {
        BUSY.with(|busy| busy.set(true));
        let mut search = Search { now: end, facts, visits: 0, open: Vec::new(), tried: Vec::new() };
        let now = [Context { state: None, facts: facts.clone(), here: true, same: Vec::new() }];
        let result = search.held(Some(end), &end.program_point(), cell, &now, false, 0);
        BUSY.with(|busy| busy.set(false));
        if std::env::var_os("TRIALDBG").is_some() { eprintln!("DBGP {cell:?} {result:?}"); }
        result.is_err()
    };
    let mut left = None;
    let mut seen = BTreeSet::new();
    // What a cell holds at the end may be what another held at the head.
    while let Some(cell) = &read.pop_first() {
        if !seen.insert(cell.clone()) {
            continue;
        }
        if seen.len() > 64 {
            return true;
        }
        let (other, differs, renamed) = in_another_pass(first, cell);
        if !differs {
            if left_freed(cell) {
                return true;
            }
            read.extend(pending());
            continue;
        }
        // Each write of the pass is looked at once, whatever is read.
        let left = left.get_or_insert_with(|| {
            let (cells, ranges) = cells_written(heads[1], end)?;
            let left = cells.into_iter().filter(|cell| { crate::instrumentation::record_deterministic_work(1); left_freed(cell) }).take(65).collect::<Vec<_>>();
            (left.len() + ranges.len() <= 64).then_some((left, ranges))
        });
        let Some((left, ranges)) = left else { return true };
        crate::instrumentation::record_deterministic_work(left.len() + ranges.len());
        let anywhere = base_varies(first, &cell.base);
        let facts = &with_head_facts(first, &ids, &renamed, facts);
        let once = !anywhere && visited_once(first, &ids, cell);
        if left.iter().any(|left| anywhere || !(once && left == cell) && !cells_apart(left, &other, facts))
            || ranges.iter().any(|range| anywhere || crate::kernel::memory_history::typed_range_disjoint_from_pointer_evidence(range, &other, 8, facts).is_none())
        {
            return true;
        }
        read.extend(pending());
    }
    false
}
fn takes_a_block(interface: &FunctionContractInterface) -> bool {
    interface.resource_requires().iter().any(|clause| {
        clause.declared_name() == Some(ResourceFact::ALLOCATION_RESOURCE_NAME)
            || clause.may_hide_a_block(|family| {
                interface
                    .composite_resource_definition(family)
                    .is_none_or(CompositeResourceDefinition::may_hide_a_block)
            })
    })
}
/// Whether `statement` may free a block.
pub(in crate::kernel) fn may_free(statement: &ProgramStatement, environment: Option<&ExecutionEnvironment>) -> bool {
    match statement {
        ProgramStatement::HeapFree { .. } => true,
        ProgramStatement::Call { callee: Some(_), .. } | ProgramStatement::CallResult { callee: Some(_), .. } => environment
            .is_none_or(|environment| environment.trial_contracts().any(|contract| takes_a_block(contract.interface()))),
        ProgramStatement::Call { function_name, .. } | ProgramStatement::CallResult { function_name, .. } => {
            let Some(environment) = environment else { return true };
            let rule = environment
                .get_verified_function_rule(function_name)
                .map(|rule| &rule.function)
                .or_else(|| environment.get_external_function_rule(function_name).map(|rule| &rule.function));
            if let Some(function) = rule {
                return takes_a_block(function.contract_interface());
            }
            // Click enters a helper with no contract.
            thread_local!(static DEPTH: Cell<usize> = const { Cell::new(0) });
            let Some(function) = environment.get_function(function_name) else { return true };
            if DEPTH.with(Cell::get) > 6 {
                return true;
            }
            DEPTH.with(|depth| depth.set(depth.get() + 1));
            let frees = may_free(function.body(), Some(environment));
            DEPTH.with(|depth| depth.set(depth.get() - 1));
            frees
        }
        ProgramStatement::CallConstruct { .. } => true,
        _ => crate::kernel::api::any_statement_child(statement, |child| may_free(child, environment)),
    }
}
pub(in crate::kernel) fn after_statement(
    entry: &ExecutionState,
    statement: &ProgramStatement,
    path: &mut StatementExecutionPath,
    environment: &ExecutionEnvironment,
) {
    if !on() {
        return;
    }
    let Some(exit) = path.outcome.state_mut() else { return };
    let compound = matches!(
        statement,
        ProgramStatement::If { .. }
            | ProgramStatement::Loop { .. }
            | ProgramStatement::Switch { .. }
            | ProgramStatement::TryCatchInt32 { .. }
            | ProgramStatement::UnwindCleanup { .. }
    );
    if !exit.memory().shares_heap_deallocations_with(entry.memory()) || !compound && may_free(statement, Some(environment)) {
        if std::env::var_os("TRIALDBG").is_some() && !flagged(exit) {
            let text = format!("{statement:?}");
            eprintln!("DBGF {compound} {} {}", exit.memory().shares_heap_deallocations_with(entry.memory()), &text[..text.len().min(300)]);
        }
        flag(exit);
    }
}

#[derive(Clone)]
struct Context {
    state: Option<Origin>,
    facts: PureFactContext,
    /// Whether the facts speak of the place walked to: not in an earlier pass.
    here: bool,
    /// Cells the walk took to be the same one.
    same: Vec<(Address, Address)>,
}
struct Search<'a> {
    now: &'a ExecutionState,
    facts: &'a PureFactContext,
    visits: usize,
    tried: Vec<Address>,
    open: Vec<(Address, bool)>,
}
fn equal(facts: &[Context], left: &Address, right: &Address) -> Option<bool> {
    let names = |cell: &Address| {
        let mut names = vec![cell.clone()];
        for (one, other) in facts.iter().filter(|context| context.here).flat_map(|context| &context.same) {
            let next = if names.contains(one) { other } else if names.contains(other) { one } else { continue };
            if !names.contains(next) {
                names.push(next.clone());
            }
        }
        names
    };
    let (lefts, rights) = (names(left), names(right));
    lefts.iter().find_map(|left| rights.iter().find_map(|right| equal_as_named(facts, left, right)))
}
fn equal_as_named(facts: &[Context], left: &Address, right: &Address) -> Option<bool> {
    if left == right {
        return Some(true);
    }
    if neighbours_apart(left, right) {
        return Some(false);
    }
    let condition = StoredConditionTerm::address_equal(left, right);
    for context in facts.iter().filter(|context| context.here) {
        if let Some(answer) = context.facts.decide_boolean_operand(condition.producer_view()) {
            return Some(answer);
        }
        if crate::kernel::reasoning::memory_resolution::pointers_proven_distinct_for_memory_resolution(left, right, &context.facts) {
            return Some(false);
        }
    }
    None
}
fn assume(facts: &[Context], left: &Address, right: &Address, value: bool) -> Vec<Context> {
    facts
        .iter()
        .map(|context| Context {
            state: context.state.clone(),
            here: context.here,
            same: context.same.iter().cloned().chain((context.here && value).then(|| (left.clone(), right.clone()))).collect(),
            facts: if context.here { context.facts.clone().assume_condition(StoredConditionTerm::address_equal(left, right), value) } else { context.facts.clone() },
        })
        .collect()
}
fn is_lost(pointer: &Address) -> bool {
    match &pointer.base {
        AddressBase::Symbolic(_) => MERGED.with(|all| all.borrow().contains_key(&pointer.base)),
        AddressBase::Load(_) => pointer
            .as_loaded_value()
            .is_some_and(|read| !read.point.is_entry_read() && !read.point.is_cell_version_at_function_entry()),
        _ => false,
    }
}
impl Search<'_> {
    fn named(&self, pointer: &Address, contexts: &[Context]) -> bool {
        let name = format!("{pointer:?}");
        let here: Vec<Context> = contexts.iter().filter(|context| context.here).cloned().collect();
        self.now.resources().facts().iter().any(|fact| {
            let resource = match fact {
                ResourceFact::Own(resource, _) | ResourceFact::View(resource) => resource,
            };
            if std::env::var_os("TRIALDBG").is_some() { eprintln!("DBGA {}", format!("{fact:?}").chars().take(300).collect::<String>()); }
            let arguments = match resource {
                Resource::Composite { arguments, .. } => arguments,
                Resource::Instance(instance) => instance.arguments(),
                Resource::Token { arguments, .. } => arguments,
                _ => return false,
            };
            if std::env::var_os("TRIALDBG").is_some() {
                eprintln!("DBGN {name}\n  IN {fact:?}");
            }
            format!("{fact:?}").contains(&name)
                || (0..arguments.len())
                    .filter_map(|index| arguments.pointer(index))
                    .any(|argument| equal(&here, argument.address(), pointer) == Some(true))
        })
    }
    fn reason(&mut self, pointer: &Address, contexts: &[Context], looped: bool, depth: usize) -> Result<(), &'static str> {
        self.visits += 1;
        WORK.with(|work| { let mut all = work.get(); all[5] = all[5].max(depth); work.set(all); });
        if self.visits > 64 || depth > limit() {
            return Err("steps");
        }
        if *pointer == Address::null() || contexts.iter().any(|context| context.here && expression::known_null(pointer.clone(), &context.facts)) {
            return Ok(());
        }
        let value = ProgramValue::pointer(pointer.clone());
        for (index, context) in contexts.iter().enumerate() {
            let state = match &context.state {
                Some(origin) => &origin.0,
                None if index == 0 => self.now,
                None => continue,
            };
            if !(index > 0 && lifted(state, pointer)) && expression::freed_pointer_use(state, &value, &context.facts).is_some() {
                return Err("freed");
            }
        }
        if points_into_live_object(self.now, pointer, Default::default(), &contexts[0].facts) || std::env::var_os("TRIALNO3").is_none() && self.named(pointer, contexts) {
            return Ok(());
        }
        // The whole class: a freed member refuses, a tracked one decides.
        let mut class = vec![pointer.clone()];
        let mut tracked = None;
        let mut next = 0;
        while next < class.len() && class.len() < 64 {
            for context in contexts.iter().filter(|context| context.here) {
                for alias in context.facts.exact_pointer_aliases(&class[next].clone()).take(8).cloned().collect::<Vec<_>>().iter() {
                    if *alias == Address::null() || class.contains(alias) {
                        continue;
                    }
                    if expression::freed_pointer_use(self.now, &ProgramValue::pointer(alias.clone()), &contexts[0].facts).is_some() && contexts[0].here {
                        return Err("freed");
                    }
                    if !is_lost(alias) && tracked.is_none() {
                        tracked = Some(alias.clone());
                    }
                    class.push(alias.clone());
                }
            }
            next += 1;
        }
        if !is_lost(pointer) {
            return Ok(());
        }
        if let Some(alias) = tracked {
            return self.reason(&alias, contexts, looped, depth + 1);
        }
        if let Some((_, then)) = self.open.iter().rev().find(|(open, _)| open == pointer) {
            return if looped && !*then || looped { Ok(()) } else { Err("cycle") };
        }
        self.open.push((pointer.clone(), looped));
        let result = self.sources(pointer, contexts, looped, depth);
        self.open.pop();
        let Err(why) = result else { return result };
        if why.ends_with("freed") || why == "steps" || why == "store-may-hit" {
            return result;
        }
        // An equal value's reason serves. Two values never serve each other.
        self.tried.push(pointer.clone());
        let mut found = result;
        for alias in &class[1..] {
            if !self.tried.contains(alias) && self.reason(alias, contexts, looped, depth + 1).is_ok() {
                found = Ok(());
                break;
            }
        }
        self.tried.pop();
        found
    }
    fn sources(&mut self, pointer: &Address, contexts: &[Context], looped: bool, depth: usize) -> Result<(), &'static str> {
        let sources = MERGED.with(|all| all.borrow().get(&pointer.base).cloned());
        if let Some(sources) = sources {
            if sources.is_empty() {
                return Err("merged");
            }
            for (source, at, pass) in sources {
                let contexts = [
                    Context { here: contexts[0].here && !pass, same: if pass { Vec::new() } else { contexts[0].same.clone() }, ..contexts[0].clone() },
                    match at {
                        Some(at) => Context { facts: at.1.clone(), state: Some(at), here: true, same: Vec::new() },
                        None => contexts[0].clone(),
                    },
                ];
                self.reason(&source, &contexts, true, depth + 1).map_err(|why| if why == "freed" { "merged-freed" } else { why })?;
            }
            return Ok(());
        }
        let read = pointer.as_loaded_value().ok_or("other")?;
        self.cell(&read.point, &read.defining_address.clone(), contexts, looped, depth, Some(pointer))
    }
    fn held(&mut self, state: Option<&ExecutionState>, point: &ProgramPoint, cell: &Address, contexts: &[Context], looped: bool, depth: usize) -> Result<(), &'static str> {
        let known = match state {
            Some(state) => state.memory().known_value(cell),
            None => point.seen_memory().memory().known_value(cell),
        };
        let value = known.unwrap_or_else(|| point.symbolic_pointer_version_load(cell, ProgramType::Void.ptr()));
        self.stored(&value, contexts, looped, depth)
    }
    fn stored(&mut self, value: &ProgramValue, contexts: &[Context], looped: bool, depth: usize) -> Result<(), &'static str> {
        let pointer = value.pointer().ok_or_else(|| { if std::env::var_os("TRIALDBG").is_some() { eprintln!("DBGV {value:?}"); } "value" })?;
        self.reason(pointer.address(), contexts, looped, depth + 1)
    }
    /// What `cell` held at `point`, a place that may have changed it.
    fn cell(&mut self, point: &ProgramPoint, cell: &Address, contexts: &[Context], looped: bool, depth: usize, read: Option<&Address>) -> Result<(), &'static str> {
        if let Some(read) = read {
            // Steps past which a held member kept the cell are not choices.
            let mut member = None;
            let mut reached = read.clone();
            while let Some(earlier) = self.now.read_before_kept(&reached, &mut member, &contexts[0].facts).or_else(|| contexts.iter().skip(1).find_map(|context| context.state.as_ref()?.0.read_before_kept(&reached, &mut None, &context.facts)))
                && earlier != reached
            {
                WORK.with(|work| { let mut all = work.get(); all[4] += 1; work.set(all); });
                reached = earlier;
                if !is_lost(&reached) {
                    break;
                }
            }
            if reached != *read {
                return self.reason(&reached, contexts, looped, depth + 1);
            }
        }
        if let Some(joined) = point.id().and_then(|id| self.now.joined_since.get(&id)).cloned() {
            for (arm, facts) in joined.arms() {
                let at = origin(arm, facts);
                let mut own = vec![contexts[0].clone(), Context { facts: at.1.clone(), state: Some(at), here: true, same: Vec::new() }];
                // What the walk assumed goes along.
                own.extend(contexts.iter().skip(1).map(|context| Context { state: None, facts: context.facts.clone(), here: context.here, same: context.same.clone() }));
                self.held(Some(arm), &arm.program_point(), cell, &own, looped, depth)?;
            }
            return Ok(());
        }
        let (steps, before, entry, id) = point.trial_steps().ok_or("other")?;
        let mut contexts = contexts.to_vec();
        let mut looped = looped;
        WORK.with(|work| {
            let mut all = work.get();
            all[0] += 1;
            all[1] += steps.len();
            all[2] = all[2].max(steps.len());
            work.set(all);
        });
        for step in steps {
            match &*step {
                MemoryDerivation::Store { pointer, value, .. } => {
                    let value = value.native().clone();
                    match equal(&contexts, pointer, cell) {
                        Some(true) => return self.stored(&value, &contexts, looped, depth),
                        Some(false) => {}
                        // A narrower store never leaves a whole pointer there.
                        None if value.pointer().is_none() && value.byte_width() < crate::kernel::C_POINTER_BYTE_WIDTH => {
                            contexts = assume(&contexts, pointer, cell, false);
                        }
                        None => {
                            WORK.with(|work| { let mut all = work.get(); all[3] += 1; work.set(all); });
                            let hit = assume(&contexts, pointer, cell, true);
                            self.stored(&value, &hit, looped, depth).map_err(|why| if why == "freed" { "store-may-hit" } else { why })?;
                            contexts = assume(&contexts, pointer, cell, false);
                        }
                    }
                }
                MemoryDerivation::RepresentationWrite { pointer, .. } => {
                    if equal(&contexts, pointer, cell) != Some(false) {
                        return Err("bytes");
                    }
                }
                MemoryDerivation::CallHavoc { mutable_ranges, kept_by_caller, variable, .. } => {
                    if let Some(copy) = COPIES.with(|all| all.borrow().get(variable).cloned()) {
                        let (to, from, bytes, before) = &*copy;
                        let found = (0..=(bytes - 8).min(512)).step_by(8).find(|by| equal(&contexts, &shifted(to, *by), cell) == Some(true));
                        if let Some(by) = found {
                            let source = shifted(from, by);
                            return self.held(Some(before), &before.program_point(), &source, &contexts, looped, depth);
                        }
                    }
                    if kept_by_caller.as_ref().is_some_and(|kept| {
                        contexts
                            .iter()
                            .filter(|context| context.here)
                            .any(|context| kept.range_holding(&context.facts, None, cell, crate::kernel::C_POINTER_BYTE_WIDTH).is_some())
                    }) {
                        continue;
                    }
                    let clear = mutable_ranges.iter().all(|range| {
                        contexts.iter().filter(|context| context.here).any(|context| {
                            crate::kernel::memory_history::typed_range_disjoint_from_pointer_evidence(range, cell, 8, &context.facts).is_some()
                        })
                        // A few whole cells are compared one by one, as stores are.
                        || range.element_width() >= 8
                            && range.constant_byte_count().or_else(|| single_element(range)).is_some_and(|bytes| {
                                bytes <= 512 && (0..i64::from(bytes) / 8).all(|at| equal(&contexts, &shifted(&range.start_pointer(), 8 * at), cell) == Some(false))
                            })
                    });
                    if !clear {
                        return Err("call");
                    }
                }
                MemoryDerivation::ObjectInitializationRecorded { pointer, call_output: Some(_), .. } => {
                    if equal(&contexts, pointer, cell) != Some(false) {
                        return Err("call");
                    }
                }
                MemoryDerivation::LoopHavoc { .. } => {
                    PENDING.with(|all| { all.borrow_mut().entry(id).or_default().insert(cell.clone()); });
                    let passes = PASSES.with(|all| all.borrow().get(&id).cloned()).unwrap_or_default();
                    looped = true;
                    for at in passes {
                        let own = [Context { here: false, ..contexts[0].clone() }, Context { facts: at.1.clone(), state: Some(at.clone()), here: true, same: Vec::new() }];
                        self.held(Some(&at.0), &at.0.program_point(), cell, &own, true, depth).map_err(|why| if why == "freed" { "pass-freed" } else { why })?;
                    }
                }
                MemoryDerivation::CellsSeeded { .. } => return Err("seeded"),
                _ => {}
            }
        }
        if before.is_empty() {
            return if entry { Ok(()) } else { Err("start") };
        }
        // One way back with nothing to choose isn't a step. The real version
        // looks the last write up instead of walking.
        let depth = if before.len() == 1 {
            self.visits = self.visits.saturating_sub(1);
            depth.saturating_sub(1)
        } else {
            depth
        };
        for point in before {
            self.held(None, &point, cell, &contexts, looped, depth)?;
        }
        Ok(())
    }
}
fn limit() -> usize {
    static LIMIT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| std::env::var("TRIAL").ok().and_then(|text| text.parse().ok()).unwrap_or(8))
}
/// Whether `pointer` may be used at `state`.
pub(in crate::kernel) fn lacks_a_reason(state: &ExecutionState, pointer: &Address, facts: &PureFactContext) -> bool {
    if std::env::var_os("TRIALDBG").is_some() && !busy() { eprintln!("DBGQ flagged {} lost {} {pointer:?}", flagged(state), is_lost(pointer)); }
    if !flagged(state) || busy() || !is_lost(pointer) {
        return false;
    }
    BUSY.with(|busy| busy.set(true));
    let mut search = Search { now: state, facts, visits: 0, open: Vec::new(), tried: Vec::new() };
    let now = [Context { state: None, facts: search.facts.clone(), here: true, same: Vec::new() }];
    WORK.with(|work| work.set([0; 6]));
    let start = std::time::Instant::now();
    let result = search.reason(pointer, &now, false, 0);
    let visits = search.visits;
    let work = WORK.with(Cell::get);
    eprintln!("DBGW {work:?} {} {} us {}", search.now.resources().facts().iter().count(), start.elapsed().as_micros(), result.is_ok());
    BUSY.with(|busy| busy.set(false));
    match result {
        Ok(()) => {
            eprintln!("DBGR ok {visits}");
            false
        }
        Err(why) => {
            eprintln!("DBGR no {why} {visits}");
            true
        }
    }
}
fn shifted(pointer: &Address, by: i64) -> Address {
    pointer.with_offset(AddressOffset::add(pointer.offset.clone(), AddressOffset::constant(by)))
}

/// `a[k]` and `a[k + 1]`, or two fields of them, lie apart.
fn neighbours_apart(left: &Address, right: &Address) -> bool {
    let parts = |offset: &AddressOffset| {
        let (mut constant, mut others, mut open) = (0i64, Vec::new(), vec![offset.clone()]);
        while let Some(part) = open.pop() {
            match part.view() {
                OffsetView::Add(left, right) => open.extend([left.clone(), right.clone()]),
                OffsetView::Constant(by) => constant += by,
                _ => others.push(part),
            }
        }
        others.sort();
        (constant, others)
    };
    let ((from, mut lefts), (to, mut rights)) = (parts(&left.offset), parts(&right.offset));
    lefts.retain(|part| rights.iter().position(|other| other == part).map(|at| rights.remove(at)).is_none());
    left.base == right.base
        && matches!((&*lefts, &*rights), ([left], [right]) if shifted_element_apart(left, right, from - to))
}
/// Whether two pointers lie apart at `left` and `right` from one place, the
/// first `by` bytes further, because their indexes are one term plus different
/// constants, as in `a[k]` and `a[k + 1]`. It holds even where an index wraps.
fn shifted_element_apart(left: &AddressOffset, right: &AddressOffset, by: i64) -> bool {
    use crate::kernel::MachineOperandView;
    let shift = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
        let ((left, more), (right, less)) = (index_and_constant(left), index_and_constant(right));
        // An unsigned index is kept as the signed word of the same bits.
        let same_variable = left
            .variable()
            .is_some_and(|variable| right.variable() == Some(variable));
        (same_variable || left.root() == right.root()).then(|| more.wrapping_sub(less))
    };
    match (left.view(), right.view()) {
        (
            OffsetView::Int32Scaled { index, byte_width },
            OffsetView::Int32Scaled {
                index: other,
                byte_width: width,
            },
        ) if byte_width == width => {
            // The indexes differ by some number that is not 0.
            shift(index.operand_view(), other.operand_view()).is_some_and(|by| by as u32 != 0)
                && width.saturating_abs().saturating_sub(by.saturating_abs()) >= 8
        }
        (
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned,
            },
            OffsetView::Int64Scaled {
                index: other,
                byte_width: width,
                unsigned: sign,
            },
        ) if (byte_width, unsigned) == (width, sign) => {
            shift(index.operand_view(), other.operand_view()).is_some_and(|shift| {
                let apart = shift.wrapping_mul(width).wrapping_add(by);
                apart.unsigned_abs() >= 8
            })
        }
        _ => false,
    }
}

/// `index` without the literals it adds or subtracts, and their sum.
fn index_and_constant(
    mut index: crate::kernel::MachineOperandView<'_>,
) -> (crate::kernel::MachineOperandView<'_>, i64) {
    let mut sum = 0i64;
    while let Some((format, op, [left, right])) = index.binary() {
        crate::instrumentation::record_deterministic_work(1);
        let literal = |term: crate::kernel::MachineOperandView<'_>| {
            let (_, bits) = term.written_literal_bits()?;
            match format.bits() {
                32 => Some(i64::from(bits as u32 as i32)),
                64 => Some(bits as u64 as i64),
                _ => None,
            }
        };
        (index, sum) = match (op, literal(left), literal(right)) {
            (MachineBinaryOp::Add, _, Some(by)) => (left, sum.wrapping_add(by)),
            (MachineBinaryOp::Add, Some(by), _) => (right, sum.wrapping_add(by)),
            (MachineBinaryOp::Subtract, _, Some(by)) => (left, sum.wrapping_sub(by)),
            _ => break,
        };
    }
    (index, sum)
}

/// The bytes of a range such as `k..k + 1`.
fn single_element(range: &crate::kernel::MemoryRange) -> Option<u32> {
    let (start, end) = range.retained_bounds();
    let ((start, from), (end, to)) = (index_and_constant(start.operand_view()), index_and_constant(end.operand_view()));
    let same = start.root() == end.root() || start.variable().is_some_and(|variable| end.variable() == Some(variable));
    (same && to.wrapping_sub(from) == 1).then(|| range.element_width())
}
