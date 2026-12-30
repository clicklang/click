use super::*;
use crate::kernel::CompareRelation;
use crate::kernel::assumptions::NumericWordKey;

/// A memory-resolution query in progress on this thread. The resolvers are
/// mutually recursive over pointers, offsets, index terms, loads, stored
/// cells, and range facts. A query met again while it is in progress is a
/// cycle through the facts and proves nothing on that path; distinct
/// queries nest freely, bounded by the terms and facts the query connects,
/// and each is answered once per fact set by the memo below.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::kernel) enum ResolutionQuery {
    PointerDistinct(Address, Address),
    CommonBaseDistinct(Address, Address),
    AddressEqual(Address, Address),
    OffsetEqual(AddressOffset, AddressOffset),
    BitvectorEqual([NumericWordKey; 2]),
    StatesMatch(SharedMemory, SharedMemory, Address),
    CanonicalMemory(SharedMemory, Address),
    RangeDisjoint(Address, Address),
    RangesSeparate(MemoryRange, MemoryRange),
    RangeContained(MemoryRange, MemoryRange),
    PointerInRange(Address, Address, [NumericWordKey; 2], u32),
}

thread_local! {
    static RESOLUTION_QUERIES_IN_PROGRESS: std::cell::RefCell<BTreeSet<ResolutionQuery>> =
        const { std::cell::RefCell::new(BTreeSet::new()) };
}

/// Registers a resolution query for as long as it runs. `enter` refuses a
/// query already in progress, noting the cycle as a truncation so the memo
/// does not cache an answer the cycle weakened.
pub(in crate::kernel) struct ResolutionQueryGuard {
    query: ResolutionQuery,
}

impl ResolutionQueryGuard {
    pub(in crate::kernel) fn enter(query: ResolutionQuery) -> Option<Self> {
        let entered = RESOLUTION_QUERIES_IN_PROGRESS
            .with(|queries| queries.borrow_mut().insert(query.clone()));
        if !entered {
            crate::kernel::assumptions::note_incomplete_reasoning();
        }
        // `then`, not `then_some`: a guard built eagerly and discarded on
        // the cycle path would run `drop` and unregister the outer query.
        entered.then(|| Self { query })
    }
}

impl Drop for ResolutionQueryGuard {
    fn drop(&mut self) {
        RESOLUTION_QUERIES_IN_PROGRESS.with(|queries| {
            queries.borrow_mut().remove(&self.query);
        });
    }
}

/// A query already in progress refuses re-entry without unregistering the
/// outer query, and distinct queries nest.
#[cfg(test)]
#[test]
fn resolution_query_guard_refuses_reentry_and_keeps_the_outer_query() {
    let pointer = |index: u64| Address::new("cell".into(), AddressOffset::constant(index as i64));
    let first = ResolutionQuery::AddressEqual(pointer(0), pointer(1));
    let second = ResolutionQuery::PointerDistinct(pointer(0), pointer(1));
    let outer = ResolutionQueryGuard::enter(first.clone()).expect("the first query registers");
    assert!(
        ResolutionQueryGuard::enter(first.clone()).is_none(),
        "re-entering the query is a cycle"
    );
    let nested = ResolutionQueryGuard::enter(second);
    assert!(nested.is_some(), "a distinct query nests");
    drop(nested);
    assert!(
        ResolutionQueryGuard::enter(first.clone()).is_none(),
        "the refused re-entry left the outer query registered"
    );
    drop(outer);
    assert!(ResolutionQueryGuard::enter(first).is_some());
}

#[cfg(test)]
#[test]
fn structural_slot_distinctness_does_not_depend_on_recursive_query_availability() {
    let _session = crate::kernel::VerificationSession::enter();
    let slot = Address::new(
        AddressBase::Symbolic(Variable(1000001)),
        AddressOffset::constant(16),
    );
    let read = slot.with_offset(AddressOffset::constant(12));
    let _outer =
        ResolutionQueryGuard::enter(ResolutionQuery::PointerDistinct(slot.clone(), read.clone()))
            .unwrap();
    assert!(pointers_proven_distinct_for_memory_resolution(
        &slot,
        &read,
        &PureFactContext::new()
    ));
    assert!(!pointers_proven_distinct_for_memory_resolution(
        &slot,
        &slot,
        &PureFactContext::new()
    ));
}

/// Whether the verification deadline has passed, noted as a truncation so
/// the memo does not cache the answer the deadline cut short.
pub(in crate::kernel) fn resolution_interrupted() -> bool {
    crate::kernel::assumptions::reasoning_interrupted()
}

/// The retained literal `bits` at `format`, the observation a written
/// literal of that format interns as.
fn literal_operand(format: MachineIntegerType, bits: u128) -> SharedMachineIntegerTerm {
    SharedMachineIntegerTerm::from_shared(format, KernelTerm::written_machine_literal(format, bits))
        .expect("machine literal")
}

/// One top-level memory-resolution equality query, keyed by fact-set content
/// identity plus the ambient DAG-bridging mode. Hot simple steps ask the
/// same handful of pointer/term equalities dozens of times while scanning
/// facts and resource contexts; the queries are pure functions of the fact
/// set, the memory DAG, and the bridging mode, so repeats are memoizable
/// with the same discipline as `decide`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum ResolutionQueryKey {
    PointerDistinct(u64, bool, Address, Address),
    AddressEqual(u64, bool, Address, Address),
    AddressOffsetEqual(u64, bool, AddressOffset, AddressOffset),
    BitvectorEqual(u64, bool, [NumericWordKey; 2]),
}

thread_local! {
    static RESOLUTION_QUERY_POSITIVE_MEMO: std::cell::RefCell<
        std::collections::HashSet<ResolutionQueryKey>,
    > = std::cell::RefCell::new(std::collections::HashSet::new());
    static RESOLUTION_QUERY_NEGATIVE_MEMO: std::cell::RefCell<
        std::collections::HashSet<(u64, ResolutionQueryKey)>,
    > = std::cell::RefCell::new(std::collections::HashSet::new());
}

const RESOLUTION_QUERY_MEMO_LIMIT: usize = 200_000;

thread_local! {
    static CANONICAL_MEMORY_CACHE: std::cell::RefCell<
        std::collections::HashMap<(super::SharedMemory, Address), SymbolicMemory>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    /// [`source_holds_cells_observable_by`], by interned state and block.
    static SOURCE_OBSERVABLE_BY_BLOCK: std::cell::RefCell<
        std::collections::HashMap<(super::SharedMemory, crate::kernel::primitives::AddressBase), bool>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    /// The producer-known source of one canonical load projection. The
    /// projected state is intentionally not given an ordinary memory-DAG
    /// derivation: one interned projection can be shared by several sources.
    /// This pointer-specific preferred edge preserves the oldest known sound
    /// source for checked load equality without pretending the projection has
    /// a unique memory parent.
    static CANONICAL_LOAD_PROJECTION_SOURCES: std::cell::RefCell<
        std::collections::HashMap<(super::SharedMemory, Address), super::SharedMemory>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    static LOAD_DEFINITION_GENERATION: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub(crate) fn clear_memory_resolution_memos() {
    RESOLUTION_QUERY_POSITIVE_MEMO.with(|memo| memo.borrow_mut().clear());
    RESOLUTION_QUERY_NEGATIVE_MEMO.with(|memo| memo.borrow_mut().clear());
}

pub(crate) fn clear_canonical_memory_cache() {
    CANONICAL_MEMORY_CACHE.with(|cache| cache.borrow_mut().clear());
    SOURCE_OBSERVABLE_BY_BLOCK.with(|memo| memo.borrow_mut().clear());
    CANONICAL_LOAD_PROJECTION_SOURCES.with(|sources| sources.borrow_mut().clear());
    advance_load_definition_generation();
}

fn advance_load_definition_generation() {
    LOAD_DEFINITION_GENERATION.with(|generation| {
        generation.set(crate::kernel::equality_graph::next_read_definition_generation());
    });
}

pub(in crate::kernel) fn load_definition_generation() -> u64 {
    LOAD_DEFINITION_GENERATION.with(std::cell::Cell::get)
}

/// Records the exact source used when load canonicalization constructs a
/// pointer-observable projection. This is a derivation record, not a cache: checked
/// evidence later names this exact edge and validates it by identity, without
/// rescanning either state. A canonical projection can be interned from
/// multiple equivalent sources, so all exact triples remain valid while the
/// oldest arena node is kept as the constant-time lookup preference. Only
/// tests construct projections now.
#[cfg(test)]
pub(in crate::kernel) fn record_canonical_load_projection(
    source: &super::SharedMemory,
    projected: &super::SharedMemory,
    pointer: &Address,
) {
    if source == projected {
        return;
    }
    let changed = CANONICAL_LOAD_PROJECTION_SOURCES.with(|sources| {
        let mut sources = sources.borrow_mut();
        let key = (projected.clone(), pointer.clone());
        if sources
            .get(&key)
            .is_none_or(|preferred| source.arena_id() < preferred.arena_id())
        {
            sources.insert(key, source.clone());
            true
        } else {
            false
        }
    });
    if changed {
        advance_load_definition_generation();
    }
}

/// Returns the retained source for an exact canonical projection endpoint.
/// The lookup is constant-time in the number of projections and never
/// reconstructs the canonical form.
pub(in crate::kernel) fn canonical_load_projection_source(
    projected: &super::SharedMemory,
    pointer: &Address,
) -> Option<super::SharedMemory> {
    CANONICAL_LOAD_PROJECTION_SOURCES.with(|sources| {
        sources
            .borrow()
            .get(&(projected.clone(), pointer.clone()))
            .cloned()
    })
}

/// The memo identity for one top-level resolution query, or `None` when the
/// query must run unmemoized. Unmemoized cases are the ones whose answers
/// are ambient-state-dependent: a nested memory-DAG cell lookup sees an
/// active lookup, and explicit proof validation crosses extra DAG edges.
/// In-progress condition decisions need no guard here: every decision cycle
/// cut records incomplete reasoning, which already blocks negative
/// caching, and a positive answer is found evidence that remains valid
/// outside the weakened context.
fn resolution_query_memo_id(assumptions: &PureFactContext) -> Option<(u64, bool)> {
    if !crate::kernel::api::memory_dag_cell_lookup_depth_is_zero() {
        return None;
    }
    if crate::kernel::api::explicit_dag_check_active() {
        return None;
    }
    // Ambient scope only: content-hashing the fact set on every top-level
    // query would cost more than many of the queries themselves. Outside any
    // scope the query runs unmemoized, as before.
    let id = crate::kernel::assumptions::ambient_assumptions_memo_id(assumptions)?;
    Some((id, crate::kernel::api::extended_dag_bridging_active()))
}

/// Runs one top-level resolution query through the memo. A `true` is found
/// evidence and stays valid however the search was pruned, so it is cached
/// unconditionally. A `false` is only the absence of a connection: it is
/// cached per memory-DAG derivation generation (new faithful edges can turn
/// it true) and never after an exact cycle cut or an observed verification
/// limit, exactly like the `decide` memo.
fn memoized_resolution_query(key: Option<ResolutionQueryKey>, run: impl FnOnce() -> bool) -> bool {
    let Some(key) = key else {
        return run();
    };
    if RESOLUTION_QUERY_POSITIVE_MEMO.with(|memo| memo.borrow().contains(&key)) {
        return true;
    }
    let generation = crate::kernel::primitives::memory_derivation_generation();
    if RESOLUTION_QUERY_NEGATIVE_MEMO
        .with(|memo| memo.borrow().contains(&(generation, key.clone())))
    {
        return false;
    }
    let epoch_before = crate::kernel::assumptions::incomplete_reasoning_epoch();
    let result = run();
    if result {
        RESOLUTION_QUERY_POSITIVE_MEMO.with(|memo| {
            let mut memo = memo.borrow_mut();
            if memo.len() >= RESOLUTION_QUERY_MEMO_LIMIT {
                memo.clear();
            }
            memo.insert(key);
        });
    } else if crate::kernel::assumptions::incomplete_reasoning_epoch() == epoch_before {
        RESOLUTION_QUERY_NEGATIVE_MEMO.with(|memo| {
            let mut memo = memo.borrow_mut();
            if memo.len() >= RESOLUTION_QUERY_MEMO_LIMIT {
                memo.clear();
            }
            memo.insert((generation, key));
        });
    }
    result
}

#[cfg(test)]
#[test]
fn expired_nested_reasoning_does_not_poison_resolution_memo() {
    // Surface planning; only this test reaches it from inside the kernel.

    clear_memory_resolution_memos();
    let key = ResolutionQueryKey::BitvectorEqual(
        7_490_001,
        false,
        [
            NumericWordKey::of_view(crate::kernel::test_terms::view(
                &crate::kernel::test_terms::int32_var(Variable(7_490_002)),
            )),
            NumericWordKey::of_view(crate::kernel::test_terms::view(
                &crate::kernel::test_terms::int32_literal(1),
            )),
        ],
    );
    // Expiry occurs inside the memo boundary, including at a helper which
    // formerly called the raw deadline checkpoint without recording a cut.
    assert!(!memoized_resolution_query(Some(key.clone()), || {
        crate::instrumentation::with_deadline(std::time::Duration::ZERO, || {
            let assumptions = PureFactContext::new();
            crate::kernel::search::ProofSearch::proves(
                &(assumptions),
                &Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(true),
                    true,
                ),
            )
        })
    }));
    assert!(memoized_resolution_query(Some(key.clone()), || true));
    assert!(memoized_resolution_query(Some(key), || panic!(
        "positive result should be cached"
    )));
    clear_memory_resolution_memos();
}

/// A pointer-distinctness query that failed inside one smart closure, keyed
/// by the unsalted content id of its fact set, the memory-DAG generation, and
/// the scope modes its answer depends on. See [`with_closure_failure_memo`].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ClosureDistinctnessFailure {
    assumptions: u64,
    lookups: u64,
    generation: u64,
    bridging: bool,
    explicit: bool,
    left: Address,
    right: Address,
}

/// Which checked fact-transport question a [`ClosureFactCheckFailure`]
/// remembers.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ClosureFactCheck {
    /// Whether a bare condition target holds in the selected live context.
    ConditionTarget,
}

/// A fact-transport check that failed inside one smart closure: its exact
/// inputs, and the scope state its answer depends on. See
/// [`closure_memoized_fact_check`].
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ClosureFactCheckFailure {
    check: ClosureFactCheck,
    propositions: Vec<Proposition>,
    after: Option<(u32, u32)>,
    assumptions: u64,
    lookups: u64,
    transitions: crate::kernel::ExecutionFacts,
    generation: u64,
    bridging: bool,
    explicit: bool,
}

thread_local! {
    static CLOSURE_DISTINCTNESS_FAILURES: std::cell::RefCell<
        Option<std::collections::HashSet<ClosureDistinctnessFailure>>,
    > = const { std::cell::RefCell::new(None) };
    static CLOSURE_TRANSPORT_FAILURES: std::cell::RefCell<
        Option<BTreeSet<ClosureFactCheckFailure>>,
    > = const { std::cell::RefCell::new(None) };
}

/// Runs one checked fact-transport question through the closure failure memo
/// ([`with_closure_failure_memo`]): outside a closure it just runs; inside
/// one, a question whose exact inputs already failed in this closure fails
/// again without being recomputed.
///
/// The state transport closure lowers one goal at every recorded state;
/// every state that holds the goal's cells unchanged lowers it to the same
/// source, so the same failing questions -- the goal's frame across the step
/// the proof could not see past -- ran once per such state, and again for
/// each of solve's strategies that reaches the closure. The key is the
/// question's whole input: its propositions (source, target, and any listed
/// facts, in order), the memory it lands in, the content id of its fact set,
/// its transition facts, the memory-DAG generation, the DAG scope modes, and
/// the cell lookups in progress. A failure that observed a cycle cut or a
/// limit is not remembered. Work is the key's size per question.
pub(crate) fn closure_memoized_fact_check(
    check: ClosureFactCheck,
    propositions: &[&Proposition],
    after: Option<&SymbolicMemory>,
    assumptions: &PureFactContext,
    transitions: &(impl ExecutionFactSource + ?Sized),
    run: impl FnOnce() -> bool,
) -> bool {
    let active = CLOSURE_TRANSPORT_FAILURES.with(|failures| failures.borrow().is_some());
    if !active {
        return run();
    }
    crate::instrumentation::record_deterministic_work(propositions.len() + transitions.len());
    let failure = ClosureFactCheckFailure {
        check,
        propositions: propositions
            .iter()
            .map(|proposition| (*proposition).clone())
            .collect(),
        after: after.map(|after| crate::kernel::intern_memory_ref(after).arena_id()),
        assumptions: crate::kernel::assumptions::unsalted_assumptions_memo_id(assumptions),
        lookups: crate::kernel::resource_tracker::cell_source::memory_dag_cell_lookups_fingerprint(
        ),
        transitions: transitions.persistent_facts(),
        generation: crate::kernel::primitives::memory_derivation_generation(),
        bridging: crate::kernel::api::extended_dag_bridging_active(),
        explicit: crate::kernel::api::explicit_dag_check_active(),
    };
    let known = CLOSURE_TRANSPORT_FAILURES.with(|failures| {
        failures
            .borrow()
            .as_ref()
            .is_some_and(|failures| failures.contains(&failure))
    });
    if known {
        return false;
    }
    let epoch_before = crate::kernel::assumptions::incomplete_reasoning_epoch();
    let result = run();
    if !result && crate::kernel::assumptions::incomplete_reasoning_epoch() == epoch_before {
        CLOSURE_TRANSPORT_FAILURES.with(|failures| {
            if let Some(failures) = failures.borrow_mut().as_mut() {
                failures.insert(failure);
            }
        });
    }
    result
}

/// Clears the closure failure memo when the outermost scope ends, including
/// on unwind.
struct ClosureFailureMemoScope {
    outermost: bool,
}

impl Drop for ClosureFailureMemoScope {
    fn drop(&mut self) {
        if self.outermost {
            CLOSURE_DISTINCTNESS_FAILURES.with(|failures| *failures.borrow_mut() = None);
            CLOSURE_TRANSPORT_FAILURES.with(|failures| *failures.borrow_mut() = None);
        }
    }
}

/// Runs one smart closure or explicit transport check with its failed
/// pointer-distinctness queries and fact-transport checks remembered for the
/// enclosing attempt's duration.
///
/// A closure that tries one goal against many candidates -- the state
/// transport closure lowers the goal at every recorded state -- asks the
/// same failing distinctness question about the goal's own loads once per
/// candidate, in contexts of equal content, where the ambient resolution memo
/// is not active: the transport check builds its own contexts. Each query may
/// cost thousands of units through the explicit-range arm, so a goal whose
/// frame cannot be proved burned the whole smart budget repeating one
/// failure instead of failing promptly.
///
/// Only failures are remembered, keyed by the cell lookups in progress (a
/// nested answer may have met an in-progress cell), and never one whose
/// computation observed a cycle cut or a limit, so a remembered answer is
/// exactly what recomputing it would return: the memo changes the closure's
/// cost, never its outcome. The key is the fact set's content id, not a
/// salted attempt id, so candidates tried as separate search attempts share
/// it; nothing outlives the closure. [`closure_memoized_fact_check`] uses the
/// same scope for whole fact-transport questions.
pub fn with_closure_failure_memo<T>(body: impl FnOnce() -> T) -> T {
    let outermost = CLOSURE_DISTINCTNESS_FAILURES.with(|failures| {
        let mut failures = failures.borrow_mut();
        if failures.is_some() {
            return false;
        }
        *failures = Some(std::collections::HashSet::new());
        true
    });
    if outermost {
        CLOSURE_TRANSPORT_FAILURES.with(|failures| *failures.borrow_mut() = Some(BTreeSet::new()));
    }
    let _scope = ClosureFailureMemoScope { outermost };
    body()
}

fn closure_distinctness_failure_key(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> Option<ClosureDistinctnessFailure> {
    let active = CLOSURE_DISTINCTNESS_FAILURES.with(|failures| failures.borrow().is_some());
    if !active {
        return None;
    }
    let (left, right) = if left <= right {
        (left.clone(), right.clone())
    } else {
        (right.clone(), left.clone())
    };
    Some(ClosureDistinctnessFailure {
        assumptions: crate::kernel::assumptions::unsalted_assumptions_memo_id(assumptions),
        lookups: crate::kernel::resource_tracker::cell_source::memory_dag_cell_lookups_fingerprint(
        ),
        generation: crate::kernel::primitives::memory_derivation_generation(),
        bridging: crate::kernel::api::extended_dag_bridging_active(),
        explicit: crate::kernel::api::explicit_dag_check_active(),
        left,
        right,
    })
}

/// Inside a closure a failed fact check is answered again without running;
/// a success is never remembered, nothing is remembered outside a closure,
/// and the memo ends with the outermost closure.
#[cfg(test)]
#[test]
fn closure_failure_memo_answers_a_repeated_failure_once() {
    let assumptions = PureFactContext::new();
    let source =
        Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
    let target =
        Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true);
    let runs = std::cell::Cell::new(0);
    let check = |answer: bool| {
        closure_memoized_fact_check(
            ClosureFactCheck::ConditionTarget,
            &[&source, &target],
            None,
            &assumptions,
            &[],
            || {
                runs.set(runs.get() + 1);
                answer
            },
        )
    };
    assert!(!check(false));
    assert!(!check(false));
    assert_eq!(runs.get(), 2, "outside a closure every check runs");
    with_closure_failure_memo(|| {
        assert!(!check(false));
        assert!(!check(false));
        with_closure_failure_memo(|| assert!(!check(false)));
    });
    assert_eq!(runs.get(), 3, "one closure runs a failed check once");
    with_closure_failure_memo(|| {
        assert!(check(true));
        assert!(check(true));
    });
    assert_eq!(runs.get(), 5, "a success is never remembered");
    with_closure_failure_memo(|| assert!(!check(false)));
    assert_eq!(runs.get(), 6, "nothing outlives the closure");
}

/// Direct evidence for store cache preservation. A miss forgets the value;
/// it must not invoke memory resolution, range selection or alias enumeration.
/// The caller separately checks that distinct addresses separate whole accesses.
pub(in crate::kernel) fn pointers_directly_distinct_for_store(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return false;
    }
    if left.blocks_proven_distinct(right)
        || constant_byte_shift(left, right).is_some_and(|shift| shift != 0)
        || assumptions
            .equality_graph
            .constant_gap(left, right)
            .is_some_and(|gap| gap != 0)
        || assumptions.exact_address_equality_value(left, right) == Some(false)
    {
        return true;
    }
    // The element indices of a common base, `int32` or 64-bit of one
    // signedness, each read by its exact comparison fact in its own format.
    // Native 64-bit equality facts keep their written orientation. Read
    // both orientations while retaining shared query operands.
    if let Some(indices) = common_base_store_indices(left, right) {
        let denied = |swapped| {
            assumptions.selected_stored_comparison_value(
                &indices.comparison(CompareRelation::Equal, swapped),
            ) == Some(false)
        };
        let below = |swapped| {
            assumptions.selected_stored_comparison_value(
                &indices.comparison(CompareRelation::LessThan, swapped),
            ) == Some(true)
        };
        if denied(false)
            || (indices.format != MachineIntegerType::Int32 && denied(true))
            || below(false)
            || below(true)
        {
            return true;
        }
    }
    let private_local = |local: &Address, value: &Address| {
        matches!(value.base, AddressBase::Symbolic(_))
            && crate::kernel::primitives::block_is_never_address_taken_local(&local.base)
            && assumptions.pointer_in_block(value, &local.base).is_none()
    };
    private_local(left, right) || private_local(right, left)
}

/// Alias check used while resolving a symbolic memory load. This deliberately
/// avoids general equality transport because that transport may itself resolve
/// memory loads.
pub(in crate::kernel) fn pointers_proven_distinct_for_memory_resolution(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    // Structural separation needs no recursive premise query. In particular,
    // a compact run's slot check may ask this while the same query is active.
    if left.blocks_proven_distinct(right)
        || (left.base == right.base
            && matches!((left.offset.view(), right.offset.view()),
                (OffsetView::Constant(a), OffsetView::Constant(b)) if a != b))
    {
        return true;
    }
    // Establish the same context identity used by nested scalar resolution at
    // the enclosing query boundary, so repeats reuse the whole answer. The
    // existing memo still excludes active cell lookups and explicit DAG checks.
    let _scope = assumptions.enter_id_scope();
    let key = resolution_query_memo_id(assumptions).map(|(id, bridging)| {
        let (left, right) = if left <= right {
            (left.clone(), right.clone())
        } else {
            (right.clone(), left.clone())
        };
        ResolutionQueryKey::PointerDistinct(id, bridging, left, right)
    });
    if key.is_none()
        && let Some(failure) = closure_distinctness_failure_key(left, right, assumptions)
    {
        let known = CLOSURE_DISTINCTNESS_FAILURES.with(|failures| {
            failures
                .borrow()
                .as_ref()
                .is_some_and(|failures| failures.contains(&failure))
        });
        if known {
            return false;
        }
        let epoch_before = crate::kernel::assumptions::incomplete_reasoning_epoch();
        let result =
            pointers_proven_distinct_for_memory_resolution_unmemoized(left, right, assumptions);
        if !result && crate::kernel::assumptions::incomplete_reasoning_epoch() == epoch_before {
            CLOSURE_DISTINCTNESS_FAILURES.with(|failures| {
                if let Some(failures) = failures.borrow_mut().as_mut() {
                    failures.insert(failure);
                }
            });
        }
        return result;
    }
    memoized_resolution_query(key, || {
        pointers_proven_distinct_for_memory_resolution_unmemoized(left, right, assumptions)
    })
}

fn pointers_proven_distinct_for_memory_resolution_unmemoized(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if left == right || resolution_interrupted() {
        return false;
    }
    let Some(_query) = ResolutionQueryGuard::enter(ResolutionQuery::PointerDistinct(
        left.clone(),
        right.clone(),
    )) else {
        return false;
    };
    left.blocks_proven_distinct(right)
        // `e[1]` is not `d[1]` when `e == d + 2`.
        || assumptions
            .equality_graph
            .constant_gap(left, right)
            .is_some_and(|gap| gap != 0)
        || crate::instrumentation::measure_operation(
            "kernel",
            "general pointer distinctness",
            "general distinctness: offset cancellation",
            || {
                pointer_offsets_with_common_base_proven_distinct_for_memory_resolution(
                    left,
                    right,
                    assumptions,
                )
            },
        )
        || crate::instrumentation::measure_operation(
            "kernel",
            "general pointer distinctness",
            "general distinctness: offset disequality",
            || {
                left.base == right.base
                    && pointer_offsets_equal_for_memory_resolution(
                        &left.offset,
                        &right.offset,
                        assumptions,
                    ) == Some(false)
            },
        )
        || assumptions.exact_address_equality_value(left, right) == Some(false)
        || crate::instrumentation::measure_operation(
            "kernel",
            "general pointer distinctness",
            "general distinctness: explicit range",
            || {
                assumptions
                    .pointers_proven_disjoint_by_explicit_range_for_memory_resolution(left, right)
            },
        )
        || crate::instrumentation::measure_operation(
            "kernel",
            "general pointer distinctness",
            "general distinctness: exact alias hop",
            || pointers_distinct_through_one_exact_alias(left, right, assumptions),
        )
        || crate::instrumentation::measure_operation(
            "kernel",
            "general pointer distinctness",
            "general distinctness: never-address-taken local",
            || never_address_taken_local_versus_pointer_value(left, right, assumptions),
        )
}

/// Whether one side is an automatic object whose address the program never
/// takes, and the other is a pointer value the verifier has not resolved.
///
/// This is what frames the commonest read of all. `p = f(); … p[0]` stores the
/// returned pointer into the caller's own `p`, and that store is itself a step
/// the read has to be told apart from; no contract can say anything about it,
/// because `p` belongs to the caller of the function whose contract is being
/// written. Structure says nothing either: a `Symbolic` block is proven
/// distinct from nothing.
///
/// The claim is about *addressability*, and it is made once for the whole
/// session by the registry behind
/// [`crate::kernel::primitives::block_is_never_address_taken_local`], whose
/// soundness argument is on that function: an object whose name is never
/// declared with an aggregate type and never appears under `&` in any function
/// body has no address any C value in this program can hold, so no pointer
/// value designates it. That is why `local_versus_argument` in
/// `AddressBase::proven_distinct` can stay the narrower structural rule and
/// this one lives here, where the assumptions are in scope.
///
/// Deferring to what the context states is the other half of the rule, and it
/// is not an optimization. An equality the context *assumes* between the
/// pointer and this very object would be refuted by the paragraph above, and a
/// refuted assumption is an inconsistent context, from which everything
/// follows. So when any exact equality places the pointer in this object's
/// block, this rule declines and leaves the answer to
/// [`pointers_distinct_through_one_exact_alias`], which substitutes the
/// equality instead of contradicting it. Today such an equality can only be
/// established, never assumed — every surface form that introduces one proves
/// it first — so the guard is a second lock on a door that is already shut.
///
/// Boundedness: one registry lookup on a name of bounded length, plus the one
/// keyed alias lookup the guard needs. No fact-set scan, no walk.
fn never_address_taken_local_versus_pointer_value(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let separated = |local: &Address, value: &Address| {
        if !matches!(value.base, AddressBase::Symbolic(_))
            || !crate::kernel::primitives::block_is_never_address_taken_local(&local.base)
        {
            return false;
        }
        crate::instrumentation::record_deterministic_work(1);
        // Defer to a stated equality that puts the pointer in this object.
        !assumptions
            .exact_pointer_aliases(value)
            .any(|alias| alias.base == local.base)
    };
    separated(left, right) || separated(right, left)
}

/// Whether one exact pointer equality resolves an unresolved pointer to an
/// address the program names, and *that* address is proven distinct from the
/// other one.
///
/// A `Symbolic` block is a pointer value, not an object the function can name:
/// [`AddressBase::proven_distinct`] separates it from nothing at all, so a
/// load through a pointer a call returned is framed only by evidence. The most
/// direct evidence a contract can state is where the pointer points --
/// `ensures result == &g[0]`, `ensures result == p` -- and this is the rule
/// that spends it. Without it, the honest `observable_by_load` keeps every
/// cell in the question and the stated equality never gets a say.
///
/// Soundness. `exact_pointer_aliases` reads the index of *assumed*
/// `AddressEqual` facts: never a derived, heuristic or disjunctive conclusion,
/// and never a `!=`. Two pointers such a fact relates are one address, so a
/// pointer proven distinct from one is proven distinct from the other; that is
/// substitution of equals, not a new separation claim.
/// The comparison retains both complete addresses, including their offsets,
/// so an entry exchanges two spellings of *one* address without extending
/// the premise to other offsets. The resolved spelling must itself be non-symbolic, so the hop
/// always moves towards a block the structural rule can decide, and the answer
/// is `false` whenever no such equality is stated.
///
/// Interior pointers may additionally use an exact zero-offset base alias,
/// but only to establish structural separation of whole objects. This route
/// never infers byte-span separation from unequal translated addresses.
///
/// Boundedness. At most two keyed lookups per side, over equalities stated
/// about that pointer or its zero-offset base, with no fact-set scan: an alias
/// of an alias is not reported. The re-ask is the ordinary query, but on a
/// pointer that is *not* unresolved, so this rule is a no-op inside it and one
/// hop cannot become a walk; `ResolutionQueryGuard` closes the remaining cycle.
fn pointers_distinct_through_one_exact_alias(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let unresolved = |pointer: &Address| {
        matches!(
            pointer.base,
            AddressBase::Symbolic(_) | AddressBase::FunctionSymbolic(_)
        )
    };
    let resolved_side_is_distinct = |pointer: &Address, other: &Address| {
        if !unresolved(pointer) {
            return false;
        }
        crate::instrumentation::record_deterministic_work(1);
        if assumptions.exact_pointer_aliases(pointer).any(|alias| {
            !unresolved(alias)
                && pointers_proven_distinct_for_memory_resolution(alias, other, assumptions)
        }) {
            return true;
        }
        if matches!(pointer.offset.view(), OffsetView::Constant(0)) {
            return false;
        }
        // An exact base alias also identifies the object of q + d. Use
        // whole-object separation only: unequal translated starting addresses
        // would not establish that multi-byte accesses cannot overlap.
        let base = pointer.with_offset(AddressOffset::constant(0));
        assumptions
            .exact_pointer_aliases(&base)
            .any(|alias| !unresolved(alias) && alias.blocks_proven_distinct(other))
    };
    resolved_side_is_distinct(left, right) || resolved_side_is_distinct(right, left)
}

fn pointer_offsets_with_common_base_proven_distinct_for_memory_resolution(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if left.base != right.base {
        return false;
    }
    let Some(_query) = ResolutionQueryGuard::enter(ResolutionQuery::CommonBaseDistinct(
        left.clone(),
        right.clone(),
    )) else {
        return false;
    };
    let zero = AddressOffset::constant(0);
    let offsets_equal = |left: &AddressOffset, right: &AddressOffset| {
        left == right
            || pointer_offsets_proven_equal_for_memory_resolution(left, right, assumptions)
    };
    let index_pair = match (left.offset.view(), right.offset.view()) {
        (OffsetView::Add(left_base, left_index), OffsetView::Add(right_base, right_index)) => {
            if offsets_equal(left_base, right_base) {
                Some((left_index, right_index))
            } else if offsets_equal(left_base, right_index) {
                Some((left_index, right_base))
            } else if offsets_equal(left_index, right_base) {
                Some((left_base, right_index))
            } else if offsets_equal(left_index, right_index) {
                Some((left_base, right_base))
            } else {
                None
            }
        }
        (OffsetView::Add(base, index), _) if offsets_equal(base, &right.offset) => {
            Some((index, &zero))
        }
        (OffsetView::Add(index, base), _) if offsets_equal(base, &right.offset) => {
            Some((index, &zero))
        }
        (_, OffsetView::Add(base, index)) if offsets_equal(&left.offset, base) => {
            Some((&zero, index))
        }
        (_, OffsetView::Add(index, base)) if offsets_equal(&left.offset, base) => {
            Some((&zero, index))
        }
        _ => None,
    };
    let Some((left_index, right_index)) = index_pair else {
        return false;
    };
    if let (Some(left), Some(right)) = (left_index.as_const(), right_index.as_const()) {
        return left != right;
    }
    if let Some(distinct) =
        wide_element_offsets_proven_distinct(left_index, right_index, assumptions)
    {
        return distinct;
    }
    let Some(element_width) = common_pointer_offset_element_width(left_index, right_index) else {
        return false;
    };
    let (Some(left_index), Some(right_index)) = (
        shared_element_index_from_offset_with_facts(left_index, element_width, assumptions),
        shared_element_index_from_offset_with_facts(right_index, element_width, assumptions),
    ) else {
        return false;
    };

    assumptions.decide_bitvector_equality_shallow_views(
        left_index.operand_view(),
        right_index.operand_view(),
    ) == Some(false)
        || assumptions.proves_stored_order_condition_for_memory_resolution(
            &crate::kernel::assumptions::index_comparison(
                CompareRelation::LessThan,
                left_index.operand_view(),
                right_index.operand_view(),
            ),
            true,
        )
        || assumptions.proves_stored_order_condition_for_memory_resolution(
            &crate::kernel::assumptions::index_comparison(
                CompareRelation::LessThan,
                right_index.operand_view(),
                left_index.operand_view(),
            ),
            true,
        )
}

/// Whether two offsets formed from unsigned 64-bit element indices of one
/// width are proven different, or `None` when either is another form.
///
/// An `Int64Scaled` offset denotes the exact product `index * width`: it is
/// folded to a constant only when that product fits `i64`, and is otherwise
/// kept as the term. Exact products of different indices differ, whatever
/// their size, so indices decided unequal, by an order or by a disequality,
/// are different offsets. This is the rule a signed 32-bit index has, where
/// distinct words are distinct exact offsets. Whether an offset lies inside
/// an object is a separate question, which the membership rule answers
/// with the object-size limit. No 32-bit reading of either index takes part.
fn wide_element_offsets_proven_distinct(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> Option<bool> {
    // A constant offset of whole elements beside a scaled index is the
    // constant index: `base[0]` against `base[k]`.
    let (left, right) = match (left.view(), right.view()) {
        (
            OffsetView::Int64Scaled {
                index: left,
                byte_width: left_width,
                unsigned: true,
            },
            OffsetView::Int64Scaled {
                index: right,
                byte_width: right_width,
                unsigned: true,
            },
        ) => {
            if left_width != right_width || left_width < 1 {
                return Some(false);
            }
            (left, right)
        }
        (
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned: true,
            },
            OffsetView::Constant(bytes),
        )
        | (
            OffsetView::Constant(bytes),
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned: true,
            },
        ) if byte_width >= 1 && bytes >= 0 && bytes % byte_width == 0 => (
            index,
            literal_operand(MachineIntegerType::UInt64, (bytes / byte_width) as u128),
        ),
        _ => return None,
    };
    let decided = |relation,
                   first: &crate::kernel::SharedMachineIntegerTerm,
                   second: &crate::kernel::SharedMachineIntegerTerm| {
        assumptions.decide_boolean_operand(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::UInt64,
                relation,
                [first.operand_view(), second.operand_view()],
            )
            .producer_view(),
        )
    };
    Some(
        decided(CompareRelation::LessThan, &left, &right) == Some(true)
            || decided(CompareRelation::LessThan, &right, &left) == Some(true)
            || decided(CompareRelation::Equal, &left, &right) == Some(false)
            || decided(CompareRelation::Equal, &right, &left) == Some(false),
    )
}

pub(in crate::kernel) fn pointers_proven_equal_for_memory_resolution(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let key = resolution_query_memo_id(assumptions).map(|(id, bridging)| {
        ResolutionQueryKey::AddressEqual(id, bridging, left.clone(), right.clone())
    });
    memoized_resolution_query(key, || {
        pointers_proven_equal_for_memory_resolution_unmemoized(left, right, assumptions)
    })
}

pub(in crate::kernel) fn pointer_offsets_proven_equal_for_memory_resolution(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> bool {
    let key = resolution_query_memo_id(assumptions).map(|(id, bridging)| {
        ResolutionQueryKey::AddressOffsetEqual(id, bridging, left.clone(), right.clone())
    });
    memoized_resolution_query(key, || {
        pointer_offsets_equal_for_memory_resolution(left, right, assumptions) == Some(true)
    })
}

fn pointers_proven_equal_for_memory_resolution_unmemoized(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return true;
    }
    // Blocks the system proves distinct (distinct heap identities, distinct
    // concrete names, locals versus
    // arguments) can never denote one address. No assumption may override
    // that structural fact: consulting assumptions here would let a
    // contradictory `Constant(false)` fact, or any bogus equality, merge
    // distinct allocations during resource normalization.
    if left.blocks_proven_distinct(right) {
        return false;
    }
    if resolution_interrupted() {
        return false;
    }
    let Some(_query) =
        ResolutionQueryGuard::enter(ResolutionQuery::AddressEqual(left.clone(), right.clone()))
    else {
        return false;
    };
    // The shared graph answers known equality first. Offset reasoning below
    // is a stronger, separately guarded judgment, not another alias walk.
    let candidate = assumptions.pointers_known_equal(left, right)
        || pointer_in_block_for_memory_resolution(right, &left.base, assumptions).is_some_and(
            |right| {
                pointer_offsets_proven_equal_for_memory_resolution(
                    &left.offset,
                    &right.offset,
                    assumptions,
                )
            },
        );
    candidate
        && !assumptions
            .pointers_proven_disjoint_by_explicit_range_for_memory_resolution(left, right)
}

/// `pointer` spelled as an address in `block`, when the two name one
/// coordinate: the same block, an affine equality class the graph maintains,
/// or two reads of one cell whose states agree on its bytes. This answers
/// where an address is; it grants no access, which the caller's provenance
/// check still decides.
pub(in crate::kernel) fn pointer_in_block_for_memory_resolution(
    pointer: &Address,
    block: &AddressBase,
    assumptions: &PureFactContext,
) -> Option<Address> {
    if pointer.base == *block {
        return Some(pointer.clone());
    }
    if let Some(aligned) = assumptions.equality_graph.pointer_in_block(pointer, block) {
        return Some(aligned);
    }
    // A cell holds a whole pointer, so two reads of it that see the same
    // bytes produce one value; the read in `block` is then this pointer
    // before its displacement.
    let read = pointer.as_loaded_value()?;
    let target = Address::new(block.clone(), AddressOffset::constant(0)).as_loaded_value()?;
    // As for a retained read's stored value (`pointer_read_stored_value`),
    // the comparison may cross cache-forgetting edges: they discard
    // knowledge but write no program bytes. A projected read is compared
    // from its source state, as its provenance is.
    (pointers_proven_equal_for_memory_resolution(
        &read.defining_address,
        &target.defining_address,
        assumptions,
    ) && crate::kernel::memory_history::pointer_reads_see_one_cell_source(&read, &target))
    .then(|| Address::new(block.clone(), read.displacement))
}

/// Equal exact observations of a native unsigned index and a signed index
/// denote the same displacement at the same element width. A truncated bit
/// pattern alone is insufficient: only the explicitly established Integer
/// equality participates, so high bits and the signed interpretation survive.
fn mixed_index_offsets_equal(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> Option<bool> {
    use crate::kernel::MachineIntegerType;
    let (wide, narrow, wide_width, narrow_width) = match (left.view(), right.view()) {
        (
            OffsetView::Int64Scaled {
                index: wide,
                byte_width: wide_width,
                unsigned: true,
            },
            OffsetView::Int32Scaled {
                index: narrow,
                byte_width: narrow_width,
            },
        )
        | (
            OffsetView::Int32Scaled {
                index: narrow,
                byte_width: narrow_width,
            },
            OffsetView::Int64Scaled {
                index: wide,
                byte_width: wide_width,
                unsigned: true,
            },
        ) => (wide, narrow, wide_width, narrow_width),
        _ => return None,
    };
    if wide_width != narrow_width || wide_width < 1 {
        return None;
    }
    let wide = wide.operand_view().observe(MachineIntegerType::UInt64)?;
    let narrow = narrow.operand_view().observe(MachineIntegerType::Int32)?;
    let wide = wide.into();
    let narrow = narrow.into();
    for (left, right) in [(&wide, &narrow), (&narrow, &wide)] {
        crate::instrumentation::record_deterministic_work(1);
        if assumptions.exact_written_condition_value(
            &crate::kernel::IntegerComparisonOperator::Equal.written_lookup(left, right),
        ) == Some(true)
        {
            return Some(true);
        }
    }
    None
}

/// A byte displacement `x * K` read as `x` elements of `K` bytes, for
/// comparison only.
///
/// `(char *)p + i * 4` keeps its written byte offset when it is formed
/// (`docs/internals/raise-lower-principle.md#lowering-is-fact-stable`), while `p + i`
/// over four-byte elements is the element index `i` at stride four. The two
/// name one address exactly when the `int32` product does not wrap: the
/// element form sign-extends `i` before scaling, the byte form sign-extends
/// the wrapped product. A signed `int32` product never wraps on a path that
/// reaches this comparison: the C multiplication refused its overflowing
/// path, and a specification product owes the same `defined(x * K)`
/// obligation where it was formed. So the reading is made without asking
/// the facts, and the read's term does not depend on them.
///
/// The equality graph joins the two offsets once the path's `defined(x * K)`
/// fact is admitted (`byte_product_offsets`). SymbolicMemory resolution also runs
/// inside the statement that forms the byte offset, before that statement's
/// facts reach the graph, so a read or store through `(char *)q + 4 * i`
/// compared against `q[i]` there reads the product itself.
///
/// Only an `int32` product by a constant from two to `INT_MAX`, at byte width
/// one, is read, and only within the offset's own `Add` tree, so the work is
/// the size of the offset. `None` when no addend is such a product: the
/// offset is then compared as written.
pub(in crate::kernel) fn byte_products_as_elements(
    offset: &AddressOffset,
) -> Option<AddressOffset> {
    match offset.view() {
        OffsetView::Add(left, right) => {
            let read_left = byte_products_as_elements(left);
            let read_right = byte_products_as_elements(right);
            if read_left.is_none() && read_right.is_none() {
                return None;
            }
            Some(AddressOffset::raw_add(
                read_left.unwrap_or_else(|| left.clone()),
                read_right.unwrap_or_else(|| right.clone()),
            ))
        }
        OffsetView::Int32Scaled {
            index: value,
            byte_width: 1,
        } => {
            let (MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right]) =
                value.operand_view().binary()?
            else {
                return None;
            };
            let (index, stride) = match (left.word32_constant(), right.word32_constant()) {
                (None, Some(stride)) => (left, stride),
                (Some(stride), None) => (right, stride),
                _ => return None,
            };
            if !(2..=i32::MAX as u32).contains(&stride) {
                return None;
            }
            crate::instrumentation::record_deterministic_work(1);
            Some(AddressOffset::int32_scaled(
                index.retain(MachineIntegerType::Int32),
                i64::from(stride),
            ))
        }
        _ => None,
    }
}

/// The number of addends a pointer offset sums.
fn addend_count(offset: &AddressOffset) -> usize {
    match offset.view() {
        OffsetView::Add(left, right) => addend_count(left) + addend_count(right),
        _ => 1,
    }
}

pub(in crate::kernel) fn pointer_offsets_equal_for_memory_resolution(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> Option<bool> {
    use crate::kernel::assumptions::{wide_index_binary, wide_index_comparison};
    if left == right {
        return Some(true);
    }
    if resolution_interrupted() {
        return None;
    }
    // A written byte product and an element index name one address when the
    // product does not wrap; compare them in element coordinates.
    let left_elements = byte_products_as_elements(left);
    let right_elements = byte_products_as_elements(right);
    if left_elements.is_some() || right_elements.is_some() {
        return pointer_offsets_equal_for_memory_resolution(
            left_elements.as_ref().unwrap_or(left),
            right_elements.as_ref().unwrap_or(right),
            assumptions,
        );
    }
    if let Some(equal) = mixed_index_offsets_equal(left, right, assumptions) {
        return Some(equal);
    }
    // Two unsigned 64-bit indices at one element width. The offset is the
    // exact product `index * width`, so equal indices are one offset and
    // unequal ones are different offsets.
    if let (
        OffsetView::Int64Scaled {
            index: left_index,
            byte_width: left_width,
            unsigned: true,
        },
        OffsetView::Int64Scaled {
            index: right_index,
            byte_width: right_width,
            unsigned: true,
        },
    ) = (left.view(), right.view())
        && left_width == right_width
        && left_width > 0
    {
        let equal = assumptions.decide_boolean_operand(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::UInt64,
                CompareRelation::Equal,
                [left_index.operand_view(), right_index.operand_view()],
            )
            .producer_view(),
        );
        match equal {
            Some(true) => return Some(true),
            Some(false) => return Some(false),
            None => {}
        }
    }
    // An unsigned 64-bit index against a constant offset of whole
    // elements: `base[x]` is `base[2]` exactly when `x == 2`, since the
    // scaled offset is the exact product.
    for (scaled, constant) in [(left, right), (right, left)] {
        if let (
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned: true,
            },
            OffsetView::Constant(bytes),
        ) = (scaled.view(), constant.view())
            && byte_width >= 1
        {
            if bytes < 0 || bytes % byte_width != 0 {
                return Some(false);
            }
            // A value the equalities pin to a constant is that constant.
            if let Some(pinned) =
                assumptions.wide_constant_from_equalities_view(value.operand_view())
            {
                return Some(pinned == (bytes / byte_width) as u64);
            }
            let index = KernelTerm::written_machine_literal(
                MachineIntegerType::UInt64,
                ((bytes / byte_width) as u64).into(),
            );
            let stated = [
                wide_index_comparison(
                    CompareRelation::Equal,
                    value.operand_view(),
                    MachineOperandView::Shared(&index),
                ),
                wide_index_comparison(
                    CompareRelation::Equal,
                    MachineOperandView::Shared(&index),
                    value.operand_view(),
                ),
            ];
            if let Some(equal) = stated.iter().find_map(|equality| {
                assumptions
                    .exact_written_condition_value(equality)
                    .or_else(|| assumptions.decide_boolean_operand(equality.producer_view()))
            }) {
                return Some(equal);
            }
        }
    }
    // An unsigned 64-bit index advanced by whole elements: `i * w + k * w`
    // is `(i + k) * w` when `i + k` does not wrap, which is how a cursor
    // stepped by one element and the element after index `i` spell one
    // address. The stepped index is compared as a 64-bit value and the
    // sum is shown to stay in range; no 32-bit reading takes part.
    for (stepped, whole) in [(left, right), (right, left)] {
        let OffsetView::Add(first, second) = stepped.view() else {
            continue;
        };
        let (index, bytes) = match (first.view(), second.view()) {
            (index @ OffsetView::Int64Scaled { .. }, OffsetView::Constant(bytes))
            | (OffsetView::Constant(bytes), index @ OffsetView::Int64Scaled { .. }) => {
                (index, bytes)
            }
            _ => continue,
        };
        let (
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned: true,
            },
            OffsetView::Int64Scaled {
                index: whole_index,
                byte_width: whole_width,
                unsigned: true,
            },
        ) = (index, whole.view())
        else {
            continue;
        };
        if byte_width != whole_width || byte_width < 1 || bytes < 1 || bytes % byte_width != 0 {
            continue;
        }
        let elements = (bytes / byte_width) as u64;
        let advanced = wide_index_binary(
            MachineBinaryOp::Add,
            index.operand_view(),
            MachineOperandView::Shared(&KernelTerm::written_machine_literal(
                MachineIntegerType::UInt64,
                elements.into(),
            )),
        );
        let same = advanced == whole_index
            || assumptions.decide_boolean_operand(
                wide_index_comparison(
                    CompareRelation::Equal,
                    advanced.operand_view(),
                    whole_index.operand_view(),
                )
                .producer_view(),
            ) == Some(true);
        if same && {
            let last = KernelTerm::written_machine_literal(
                MachineIntegerType::UInt64,
                (u64::MAX - elements).into(),
            );
            assumptions.decide_boolean_operand(
                wide_index_comparison(
                    CompareRelation::LessEqual,
                    index.operand_view(),
                    MachineOperandView::Shared(&last),
                )
                .producer_view(),
            ) == Some(true)
        } {
            return Some(true);
        }
    }
    // Addends both offsets share cancel exactly, and constants regroup:
    // `s + 5` is `(s + 4) + 1`, which is how a field's element and a run's
    // base spell one address. Only sums are split, so a pair of leaves pays
    // nothing.
    if matches!(left.view(), OffsetView::Add(..)) || matches!(right.view(), OffsetView::Add(..)) {
        let (rest_left, rest_right) =
            crate::kernel::assumptions::cancel_common_offset_addends(left, right);
        if let (Some(left), Some(right)) = (rest_left.as_const(), rest_right.as_const()) {
            return Some(left == right);
        }
        // `x + a == x + b` exactly when `a == b`, so once a shared addend
        // cancels, the remainder is the whole question. Decide it there:
        // the rebuilds and decisions below would otherwise read every
        // shared term again on both sides.
        if (rest_left != *left || rest_right != *right)
            && addend_count(&rest_left) + addend_count(&rest_right)
                < addend_count(left) + addend_count(right)
        {
            return pointer_offsets_equal_for_memory_resolution(
                &rest_left,
                &rest_right,
                assumptions,
            );
        }
        if let Some(equal) = mixed_index_offsets_equal(&rest_left, &rest_right, assumptions) {
            return Some(equal);
        }
        // What is left after cancelling may be an unsigned 64-bit index
        // against a constant, `base + x` against `base`: the rule above
        // reads that pair, and the question is strictly smaller.
        if matches!(
            (rest_left.view(), rest_right.view()),
            (
                OffsetView::Int64Scaled { unsigned: true, .. },
                OffsetView::Constant(_)
            ) | (
                OffsetView::Constant(_),
                OffsetView::Int64Scaled { unsigned: true, .. }
            )
        ) && let Some(equal) =
            pointer_offsets_equal_for_memory_resolution(&rest_left, &rest_right, assumptions)
        {
            return Some(equal);
        }
    }
    let _query =
        ResolutionQueryGuard::enter(ResolutionQuery::OffsetEqual(left.clone(), right.clone()))?;
    if let Some(value) = assumptions.exact_address_offset_equality_value(left, right) {
        return Some(value);
    }
    // These classes denote exact byte offsets, unlike the wrapping scalar
    // index equalities consulted by the guarded rebuild below.
    if assumptions.equality_graph.has_term_equivalences()
        && assumptions.equality_graph.are_offsets_equal(left, right)
    {
        return Some(true);
    }
    // A field displacement plus one signed index is an exact byte offset,
    // not a modular sum of element indices. Move the constant displacement
    // to the concrete side before consulting the existing equality facts.
    // This lets `4 + 4*i == 8` use `i == 1` without general arithmetic search.
    if let Some(width) = common_pointer_offset_element_width(left, right) {
        for (indexed, concrete) in [(left, right), (right, left)] {
            let Some(concrete) = concrete.as_const() else {
                continue;
            };
            if concrete % i64::from(width) != 0 {
                continue;
            }
            let Some(delta) = exact_element_delta_from_offset(indexed, width) else {
                continue;
            };
            let Some(expected) = (concrete / i64::from(width)).checked_sub(delta.constant) else {
                continue;
            };
            let Ok(expected) = i32::try_from(expected) else {
                return Some(false);
            };
            let expected_bits = expected as u32;
            if delta.index.operand_view().word32_constant() == Some(expected_bits) {
                return Some(true);
            }
            let expected = KernelTerm::written_machine_literal(
                MachineIntegerType::Int32,
                expected_bits.into(),
            );
            if let Some(value) = assumptions.exact_int32_equality_value_views(
                delta.index.operand_view(),
                MachineOperandView::Shared(&expected),
            ) {
                return Some(value);
            }
            if assumptions.equality_graph.are_int32_equal(
                delta.index.operand_view(),
                MachineOperandView::Shared(&expected),
            ) {
                return Some(true);
            }
        }
    }
    if let Some(element_width) = common_pointer_offset_element_width(left, right)
        && let (Some(left_index), Some(right_index)) = (
            shared_element_index_from_offset_with_facts(left, element_width, assumptions),
            shared_element_index_from_offset_with_facts(right, element_width, assumptions),
        )
    {
        // The rebuilt indices are residues modulo 2^32. Unequal residues
        // refute exact offset equality, but equal residues affirm it only
        // when both rebuilds are proved not to wrap. Keep this check at the
        // offset boundary so every scalar equality source obeys it.
        let exact = std::cell::OnceCell::new();
        let exact = || {
            *exact.get_or_init(|| {
                assumptions.element_index_rebuild_is_exact_for_width(left, element_width)
                    && assumptions.element_index_rebuild_is_exact_for_width(right, element_width)
            })
        };
        if let (Some(left), Some(right)) = (
            crate::kernel::assumptions::exact_signed_constant_view(
                left_index.operand_view(),
                assumptions,
            ),
            crate::kernel::assumptions::exact_signed_constant_view(
                right_index.operand_view(),
                assumptions,
            ),
        ) {
            if left != right {
                return Some(false);
            }
            if exact() {
                return Some(true);
            }
        }
        if int32_operand_values_equal_for_memory_resolution(
            left_index.operand_view(),
            right_index.operand_view(),
            assumptions,
        ) && exact()
        {
            return Some(true);
        }
        if let Some(equal) = assumptions.decide_bitvector_equality_shallow_views(
            left_index.operand_view(),
            right_index.operand_view(),
        ) && (!equal || exact())
        {
            return Some(equal);
        }
        // An element index whose recorded constant bounds exclude a constant
        // index is a different word, so the two offsets differ: `1 <= u`
        // places `loc[u]` off `loc[0]` exactly as `u != 0` would. Only the
        // disequality follows: distinct words are distinct residues, and so
        // distinct exact offsets, whatever the rebuilt indices wrapped. The
        // bounds are the ones filed under the index itself, one keyed lookup
        // (`indexed_constant_interval`): this comparison runs for every pair
        // of cells a store or load is placed against, so it may not search.
        let excluded = |symbolic: MachineOperandView<'_>, constant: MachineOperandView<'_>| {
            let Some(constant) = crate::kernel::assumptions::signed_index_constant(constant) else {
                return false;
            };
            assumptions
                .indexed_constant_interval_view(symbolic, false)
                .is_some_and(|(low, high)| constant < low || high < constant)
        };
        if excluded(left_index.operand_view(), right_index.operand_view())
            || excluded(right_index.operand_view(), left_index.operand_view())
        {
            return Some(false);
        }
    }
    // Addition of equal exact byte offsets preserves equality even when
    // folding the whole sum into an int32 index would wrap. Reach this only
    // after cheaper scalar comparisons have failed to decide the question.
    if let (OffsetView::Add(left_a, left_b), OffsetView::Add(right_a, right_b)) =
        (left.view(), right.view())
        && pointer_offsets_proven_equal_for_memory_resolution(left_a, right_a, assumptions)
        && pointer_offsets_proven_equal_for_memory_resolution(left_b, right_b, assumptions)
    {
        return Some(true);
    }
    match (left.as_const(), right.as_const()) {
        (Some(left), Some(right)) => Some(left == right),
        _ => None,
    }
}

/// `(char *)q + i * 4` and `q + i` over four-byte elements are one address,
/// in either operand order of the product and beside a shared base, with or
/// without bounds on `i`: a signed product's no-overflow is owed where it is
/// formed, so the comparison reads no facts for it
/// (`docs/internals/raise-lower-principle.md#lowering-is-fact-stable`). An
/// index the facts keep off `i` still makes them differ.
#[cfg(test)]
#[test]
fn a_byte_product_offset_is_its_element_offset_whatever_the_facts_say() {
    use crate::kernel::KernelTerm;
    use crate::kernel::test_terms::{
        folded_multiply, int32_literal, int32_var, root_condition, scale_int32_root,
    };
    let index = int32_var(Variable(861));
    let other = int32_var(Variable(862));
    let base = scale_int32_root(int32_var(Variable(863)), 4);
    let bytes =
        |product: KernelTerm| AddressOffset::add(base.clone(), scale_int32_root(product, 1));
    let elements =
        |index: &KernelTerm| AddressOffset::add(base.clone(), scale_int32_root(index.clone(), 4));
    let bounded = PureFactContext::new()
        .assume_condition_field(
            root_condition::signed_less_equal(int32_literal(0), index.clone()),
            true,
        )
        .assume_condition_field(
            root_condition::signed_less_than(index.clone(), int32_literal(4)),
            true,
        );
    for product in [
        folded_multiply(index.clone(), int32_literal(4)),
        folded_multiply(int32_literal(4), index.clone()),
    ] {
        assert_eq!(
            pointer_offsets_equal_for_memory_resolution(
                &bytes(product.clone()),
                &elements(&index),
                &bounded
            ),
            Some(true)
        );
        // The product's no-overflow is owed where it is formed, so the
        // comparison is the same without the bounds on `index`.
        assert_eq!(
            pointer_offsets_equal_for_memory_resolution(
                &bytes(product.clone()),
                &elements(&index),
                &PureFactContext::new()
            ),
            Some(true),
        );
        let apart = bounded.clone().assume_condition_field(
            root_condition::int32_equal(index.clone(), other.clone()),
            false,
        );
        assert_eq!(
            pointer_offsets_equal_for_memory_resolution(&bytes(product), &elements(&other), &apart),
            Some(false)
        );
    }
}

#[cfg(test)]
#[test]
fn indexed_field_offsets_use_exact_displacements() {
    use crate::kernel::test_terms::{int32_literal, int32_var, root_condition, scale_int32_root};
    let index = int32_var(Variable(849));
    let offset = AddressOffset::add(
        AddressOffset::constant(4),
        scale_int32_root(index.clone(), 4),
    );
    let assumptions = PureFactContext::new().assume_condition_field(
        root_condition::int32_equal(index.clone(), int32_literal(1)),
        true,
    );
    let concrete = AddressOffset::constant(8);
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&offset, &concrete.clone(), &assumptions),
        Some(true)
    );
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&concrete.clone(), &offset, &assumptions),
        Some(true)
    );
    let boundary = PureFactContext::new().assume_condition_field(
        root_condition::int32_equal(index, int32_literal(i32::MAX as u32)),
        true,
    );
    // Adding the field offset happens after sign extension: it must not
    // wrap i32::MAX + 1 to i32::MIN before comparing byte addresses.
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(
            &offset,
            &(AddressOffset::constant(i64::from(i32::MIN) * 4)).clone(),
            &boundary
        ),
        Some(false)
    );
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(
            &offset,
            &(AddressOffset::constant((i64::from(i32::MAX) + 1) * 4)).clone(),
            &boundary
        ),
        Some(true)
    );
}

#[cfg(test)]
#[test]
fn a_constant_index_outside_the_recorded_bounds_is_a_different_offset() {
    use crate::kernel::test_terms::{int32_literal, int32_var, root_condition, scale_int32_root};
    let index = int32_var(Variable(851));
    let scaled = scale_int32_root(index.clone(), 4);
    let at_least_one = PureFactContext::new().assume_condition_field(
        root_condition::signed_less_equal(int32_literal(1), index.clone()),
        true,
    );
    for constant in [0, -4] {
        let concrete = AddressOffset::constant(constant);
        assert_eq!(
            pointer_offsets_equal_for_memory_resolution(&scaled, &concrete.clone(), &at_least_one),
            Some(false)
        );
        assert_eq!(
            pointer_offsets_equal_for_memory_resolution(&concrete.clone(), &scaled, &at_least_one),
            Some(false)
        );
    }
    // `1 <= u` leaves `u == 1` open: nothing is decided about `a[1]`.
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(
            &scaled,
            &AddressOffset::constant(4).clone(),
            &at_least_one
        ),
        None
    );
    let unbounded = PureFactContext::new();
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(
            &scaled,
            &AddressOffset::constant(0).clone(),
            &unbounded
        ),
        None
    );
}

#[cfg(test)]
#[test]
fn memory_resolution_uses_graph_offset_congruence_in_branch_scope() {
    use crate::kernel::test_terms::{int32_var, root_condition, scale_int32_root};
    let scalar = |id: u64| int32_var(Variable(91_000 + id));
    let offset =
        |id| AddressOffset::add(AddressOffset::constant(4), scale_int32_root(scalar(id), 4));
    let named = AddressOffset::variable(Variable(91_100));
    let named_fact = StoredConditionTerm::address_offset_equal(&offset(2), &named.clone());
    let scalar_fact = root_condition::int32_equal(scalar(1), scalar(2));
    let parent = PureFactContext::new().assume_condition_field(named_fact.clone(), true);
    let branch = parent
        .clone()
        .assume_condition_field(scalar_fact.clone(), true);
    let pointer = |offset| Address::new(AddressBase::ExternalArgument, offset);

    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&offset(1), &named.clone(), &parent),
        None
    );
    assert!(!pointers_proven_equal_for_memory_resolution(
        &pointer(offset(1)),
        &pointer(named.clone()),
        &parent,
    ));
    let _scope = branch.enter_id_scope();
    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&offset(1), &named.clone(), &branch),
        Some(true)
    );
    assert!(pointers_proven_equal_for_memory_resolution(
        &pointer(offset(1)),
        &pointer(named.clone()),
        &branch,
    ));
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);

    let restricted = branch.restricted_to_facts(&[], &[]);
    assert_ne!(
        pointer_offsets_equal_for_memory_resolution(&offset(1), &named.clone(), &restricted),
        Some(true)
    );
    let scalar_only = PureFactContext::new().assume_condition_field(scalar_fact, true);
    assert_ne!(
        pointer_offsets_equal_for_memory_resolution(&offset(1), &named.clone(), &scalar_only),
        Some(true)
    );
}

#[cfg(test)]
#[test]
fn memory_resolution_uses_pointer_classes_across_blocks() {
    let pointer = |block: u64, offset| {
        Address::new(
            AddressBase::Symbolic(Variable(91_200 + block)),
            AddressOffset::constant(offset),
        )
    };
    let first = StoredConditionTerm::address_equal(&pointer(0, 0), &pointer(1, 4));
    let second = StoredConditionTerm::address_equal(&pointer(1, 4), &pointer(2, 8));
    let parent = PureFactContext::new().assume_condition_field(first, true);
    let branch = parent.clone().assume_condition_field(second.clone(), true);
    assert!(!pointers_proven_equal_for_memory_resolution(
        &pointer(0, 12),
        &pointer(2, 20),
        &parent,
    ));
    assert!(pointers_proven_equal_for_memory_resolution(
        &pointer(0, 12),
        &pointer(2, 20),
        &branch,
    ));
}

#[cfg(test)]
#[test]
fn memory_resolution_graph_offsets_keep_load_states_distinct() {
    let _session = crate::kernel::VerificationSession::enter();
    let before = crate::kernel::intern_memory(SymbolicMemory::new().with_block("offset-load", 16));
    use crate::kernel::test_terms::{int32_var, root_condition, scale_int32_root};
    let scalar = |id: u64| int32_var(Variable(95_000 + id));
    let address = |index| Address::new("offset-load".into(), scale_int32_root(index, 4));
    let loaded = |memory: &SharedMemory, index| {
        int32_var(crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &address(index),
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let after = crate::kernel::intern_memory(before.memory().clone().store(
        address(scalar(1)),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let left = scale_int32_root(loaded(&before, scalar(1)), 4);
    let right = scale_int32_root(loaded(&before, scalar(2)), 4);
    let changed = scale_int32_root(loaded(&after, scalar(2)), 4);
    let context = PureFactContext::new()
        .assume_condition_field(root_condition::int32_equal(scalar(1), scalar(2)), true);
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&left, &right, &context),
        Some(true)
    );
    assert_ne!(
        pointer_offsets_equal_for_memory_resolution(&left, &changed, &context),
        Some(true)
    );
}

/// Substitute only stated scalar constants in an address, then use the
/// cell map's exact index. Work is proportional to this address expression.
pub(in crate::kernel) fn pointer_with_exact_index_constants(
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Address {
    enum Task<'a> {
        Visit(&'a AddressOffset),
        Add,
    }
    let mut work = vec![Task::Visit(&pointer.offset)];
    let mut values = Vec::new();
    while let Some(task) = work.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match task {
            Task::Visit(offset) => match offset.view() {
                OffsetView::Add(left, right) => {
                    work.push(Task::Add);
                    work.push(Task::Visit(right));
                    work.push(Task::Visit(left));
                }
                OffsetView::Int32Scaled { index, byte_width } => {
                    values.push(
                        crate::kernel::assumptions::exact_signed_constant_view(
                            index.operand_view(),
                            assumptions,
                        )
                        .and_then(|index| i32::try_from(index).ok())
                        .and_then(|index| i64::from(index).checked_mul(byte_width))
                        .map(AddressOffset::constant)
                        .unwrap_or_else(|| offset.clone()),
                    );
                }
                OffsetView::Int64Scaled { .. } => {
                    values.push(
                        crate::kernel::assumptions::exact_wide_scaled_offset_constant(
                            offset,
                            assumptions,
                        )
                        .map(AddressOffset::constant)
                        .unwrap_or_else(|| offset.clone()),
                    );
                }
                OffsetView::Constant(_) | OffsetView::Variable(_) => values.push(offset.clone()),
            },
            Task::Add => {
                let right = values.pop().expect("right offset");
                let left = values.pop().expect("left offset");
                if let (Some(left), Some(right)) = (left.as_const(), right.as_const())
                    && left.checked_add(right).is_none()
                {
                    return pointer.clone();
                }
                values.push(AddressOffset::add(left, right));
            }
        }
    }
    pointer.with_offset(values.pop().expect("pointer offset"))
}

/// Resolve this address through exact cells, recorded scalar/pointer aliases,
/// and the indexed interval of cells with the same base address.
fn stored_value_at_equal_pointer(
    memory: &SymbolicMemory,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    if let Some(value) = memory.known_value(pointer) {
        return Some(value);
    }
    if let Some(value) = memory.known_union_value(pointer, ProgramType::Int32) {
        return Some(value);
    }
    let normalized = pointer_with_exact_index_constants(pointer, assumptions);
    if normalized != *pointer
        && let Some(value) = memory
            .known_value(&normalized)
            .or_else(|| memory.known_union_value(&normalized, ProgramType::Int32))
    {
        return Some(value);
    }
    if let OffsetView::Int32Scaled { index, byte_width } = pointer.offset.view()
        && let Some(value) = assumptions
            .recorded_equality_class_view(index.operand_view())
            .into_iter()
            .find_map(|member| {
                memory
                    .known_value(
                        &pointer
                            .with_offset(AddressOffset::int32_scaled(member.clone(), byte_width)),
                    )
                    .or_else(|| {
                        memory.known_union_value(
                            &pointer.with_offset(AddressOffset::int32_scaled(member, byte_width)),
                            ProgramType::Int32,
                        )
                    })
            })
    {
        return Some(value);
    }
    // A load equality asks about this address and its stated aliases, not
    // every stored cell. Recursively trying every cell here makes a failed
    // equality query branch again at each nested load in a pointer.
    assumptions
        .exact_pointer_aliases(pointer)
        .cloned()
        .chain(assumptions.exact_pointer_offset_aliases(pointer))
        .find_map(|alias| {
            crate::instrumentation::record_deterministic_work(1);
            memory
                .known_value(&alias)
                .or_else(|| memory.known_union_value(&alias, ProgramType::Int32))
        })
        .or_else(|| {
            // Add(root, displacement) occupies one contiguous map interval.
            // Query that interval instead of visiting unrelated objects in
            // the shared ExternalArgument block.
            let mut root = &pointer.offset;
            while let OffsetView::Add(left, _) = root.view() {
                root = left;
            }
            if matches!(root.view(), OffsetView::Constant(_)) {
                return None;
            }
            let first = pointer.with_offset(AddressOffset::raw_add(
                root.clone(),
                AddressOffset::constant(i64::MIN),
            ));
            memory
                .cells
                .concrete()
                .range(first..)
                .take_while(|(stored, _)| {
                    stored.base == pointer.base
                        && matches!(stored.offset.view(), OffsetView::Add(left, _) if left == root)
                })
                .find_map(|(stored, value)| {
                    crate::instrumentation::record_deterministic_work(1);
                    pointers_proven_equal_for_memory_resolution(pointer, stored, assumptions)
                        .then(|| value.native().clone())
                })
                .or_else(|| {
                    memory
                        .cells
                        .runs_based_at(&pointer.base, root)
                        .find_map(|run| {
                            run_value_at_equal_displaced_pointer(run, pointer, root, assumptions)
                        })
                })
        })
}

/// [`stored_value_at_equal_pointer`]'s interval scan over one run: the value
/// of a live slot spelled `root + shift` that `pointer` is proven equal to.
///
/// Only a run based exactly at `root` has such slots (every slot past the
/// first is spelled `root + shift`). Every slot is `root` plus its own
/// constant, so a pointer at `root` plus a constant can be proven at only the
/// slot at that constant; one at `root` plus a scaled index can be proven at
/// a slot only when the facts pin the index to one value, and then only at
/// the slot that value names. An index the facts do not pin names no slot.
/// Any other displacement is asked slot by slot, as the concrete cells are.
fn run_value_at_equal_displaced_pointer(
    run: &crate::kernel::primitives::CellRun,
    pointer: &Address,
    root: &AddressOffset,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    crate::instrumentation::record_deterministic_work(1);
    if run.base().base != pointer.base || run.base().offset != *root || run.live_count() == 0 {
        return None;
    }
    let displacement = match run_access(run, pointer) {
        RunAccess::DistinctBlock => return None,
        RunAccess::Shift(shift) => Some(shift),
        RunAccess::Scaled {
            index,
            scale,
            shift,
        } => {
            let pinned = crate::kernel::assumptions::exact_signed_constant_view(
                index.operand_view(),
                assumptions,
            )
            .or_else(|| {
                assumptions
                    .signed_interval_view(index.operand_view())
                    .filter(|(low, high)| low == high)
                    .map(|(low, _)| low)
            });
            let pinned = pinned?;
            pinned
                .checked_mul(scale)
                .and_then(|bytes| bytes.checked_add(shift))
        }
        // The same for an unsigned 64-bit index, whose product is exact.
        RunAccess::ScaledWide {
            index,
            scale,
            shift,
        } => {
            let pinned = crate::kernel::assumptions::exact_sixty_four_bit_constant_view(
                index.operand_view(),
                true,
                assumptions,
            )?;
            pinned
                .checked_mul(scale)
                .and_then(|bytes| bytes.checked_add(shift))
        }
        RunAccess::Other => None,
    };
    if let Some(displacement) = displacement {
        let width = i64::from(run.element_width());
        if displacement <= 0 || displacement % width != 0 {
            return None;
        }
        let index = u32::try_from(displacement / width).ok()?;
        return (index < run.count() && !run.holes().contains(index)).then(|| run.value(index));
    }
    run.live_indexes()
        .filter(|index| *index > 0)
        .find_map(|index| {
            crate::instrumentation::record_deterministic_work(1);
            let stored = run.slot_pointer(index);
            pointers_proven_equal_for_memory_resolution(pointer, &stored, assumptions)
                .then(|| run.value(index))
        })
}

/// A structural state comparison needs positive evidence for the two
/// selected reads, including the full width recorded at either point.
fn selected_read_values_equal(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let (
        Some((left_point, left_pointer, left_kind)),
        Some((right_point, right_pointer, right_kind)),
    ) = (left.written_read_parts(), right.written_read_parts())
    else {
        return false;
    };
    left_kind == right_kind
        && pointers_proven_equal_for_memory_resolution(left_pointer, right_pointer, assumptions)
        && !loads_lack_recorded_equality(left_point, right_point, left_pointer, left_kind)
        && memory_states_match_for_resolution(
            &left_point.seen_memory(),
            &right_point.seen_memory(),
            left_pointer,
            read_pair_access_width(left_point, right_point, left_pointer, left_kind),
            assumptions,
        )
}

/// Whether two bit-vector words are equal by the memory-resolution rules,
/// over operands in either form; a written sub-operand stays written.
/// Identity is the predicate word's, which compares exact written keys
/// first. Only the scaled offset rule exports, because address offsets are
/// written-native.
pub(in crate::kernel) fn bitvector_operands_proven_equal_for_memory_resolution(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    if same_operand(left, right) {
        return true;
    }
    let scope = resolution_query_memo_id(assumptions);
    let operands = scope.map(|_| [left, right].map(NumericWordKey::of_view));
    let key = scope
        .zip(operands.as_ref())
        .map(|((id, bridging), operands)| {
            ResolutionQueryKey::BitvectorEqual(id, bridging, operands.clone())
        });
    memoized_resolution_query(key, || {
        bitvector_operands_equal_for_memory_resolution_unmemoized(
            left,
            right,
            assumptions,
            operands,
        )
    })
}

/// Predicate-word identity: equal by exact written key where both have one.
/// A comparison neither keys nor promotion ranks decide would export a typed
/// root; it counts as not identical (none occur in the mdtest corpus).
fn same_operand(left: MachineOperandView<'_>, right: MachineOperandView<'_>) -> bool {
    crate::kernel::PredicateWord::from_operand(left)
        .same_without_export(crate::kernel::PredicateWord::from_operand(right))
}

/// The point, address and kind of a load operand: a written or typed read
/// that is not a variable.
fn load_operand(
    operand: MachineOperandView<'_>,
) -> Option<(crate::kernel::SharedMemory, &Address, LoadKind)> {
    if operand.variable().is_some() {
        return None;
    }
    operand
        .written_read_parts()
        .map(|(point, pointer, kind)| (point.seen_memory(), pointer, kind))
}

/// A recorded equality at either stride suffices. Fold literal indices
/// as their signed Int32 displacement. Keep the supplied symbolic producer
/// and the exact stride when consulting the offset table.
fn equal_by_exact_index_offset(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    assumptions.has_recorded_address_offset_equalities()
        && [1, 4].into_iter().any(|byte_width| {
            let offset = |v: MachineOperandView<'_>| match v.word32_constant() {
                Some(bits) => AddressOffset::constant(i64::from(bits as i32) * byte_width),
                None => {
                    AddressOffset::int32_scaled(v.retain(MachineIntegerType::Int32), byte_width)
                }
            };
            assumptions.exact_address_offset_equality_value(&offset(left), &offset(right))
                == Some(true)
        })
}

fn bitvector_operands_equal_for_memory_resolution_unmemoized(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    operands: Option<[NumericWordKey; 2]>,
) -> bool {
    use crate::kernel::MachineOperandView as V;
    let equal = |left: V<'_>, right: V<'_>| {
        bitvector_operands_proven_equal_for_memory_resolution(left, right, assumptions)
    };
    if let (Some(left), Some(right)) = (
        crate::kernel::assumptions::exact_signed_constant_view(left, assumptions),
        crate::kernel::assumptions::exact_signed_constant_view(right, assumptions),
    ) {
        return left == right;
    }
    if resolution_interrupted() {
        return false;
    }
    let operands = operands.unwrap_or_else(|| [left, right].map(NumericWordKey::of_view));
    let Some(_query) = ResolutionQueryGuard::enter(ResolutionQuery::BitvectorEqual(operands))
    else {
        return false;
    };
    // A load variable is its load for equality reasoning, as in the
    // written routine.
    let origin = |operand: V<'_>| {
        let read =
            crate::kernel::eval::registered_load_origin_read_for_variable(operand.variable()?)?;
        let kind = read.written_read_parts().2;
        let format = match kind {
            LoadKind::Float32 => MachineIntegerType::Int32,
            LoadKind::Float64 | LoadKind::Algebraic(_) => MachineIntegerType::UInt64,
            _ => kind.written_integer_format().expect("integer read"),
        };
        Some(read.producer(format))
    };
    let [left_origin, right_origin] = [left, right].map(origin);
    if (left_origin.is_some() || right_origin.is_some())
        && equal(
            left_origin.as_ref().map_or(left, V::Shared),
            right_origin.as_ref().map_or(right, V::Shared),
        )
    {
        return true;
    }
    if assumptions.int32_values_known_equal_views(left, right) {
        return true;
    }
    if crate::kernel::api::atomic_loads_equal_along_memory_derivations(left, right) {
        return true;
    }
    // Address offsets are written-native: this rule exports a typed operand.
    if equal_by_exact_index_offset(left, right, assumptions) {
        return true;
    }

    for (load, other, load_left) in [(left, right, true), (right, left, false)] {
        if let Some((memory, pointer, LoadKind::Int32)) = load_operand(load)
            && let Some(ProgramValue::Int32(value)) =
                stored_value_at_equal_pointer(memory.memory(), pointer, assumptions)
            && !same_operand(value.operand_view(), load)
            && (if load_left {
                equal(value.operand_view(), other)
            } else {
                equal(other, value.operand_view())
            })
        {
            return true;
        }
    }
    if let Some((left, right)) = operand_equality_after_additive_cancellation(left, right) {
        return equal(left.view(), right.view());
    }
    let zero = KernelTerm::written_machine_literal(crate::kernel::MachineIntegerType::Int32, 0);
    let zero = V::Shared(&zero);
    if let Some((
        crate::kernel::MachineIntegerType::Int32,
        crate::kernel::MachineBinaryOp::Add,
        [base, addend],
    )) = left.binary()
        && ((equal(base, right) && equal(addend, zero))
            || (equal(addend, right) && equal(base, zero)))
    {
        return true;
    }
    if let Some((
        crate::kernel::MachineIntegerType::Int32,
        crate::kernel::MachineBinaryOp::Add,
        [base, addend],
    )) = right.binary()
        && ((equal(left, base) && equal(addend, zero))
            || (equal(left, addend) && equal(base, zero)))
    {
        return true;
    }
    match (left.binary(), right.binary()) {
        (
            Some((left_format, left_op, [left_a, left_b])),
            Some((right_format, right_op, [right_a, right_b])),
        ) if left_format == right_format
            && left_op == right_op
            && matches!(
                left_format,
                crate::kernel::MachineIntegerType::Int32
                    | crate::kernel::MachineIntegerType::UInt32
            )
            && matches!(
                left_op,
                crate::kernel::MachineBinaryOp::Add
                    | crate::kernel::MachineBinaryOp::Subtract
                    | crate::kernel::MachineBinaryOp::Multiply
            ) =>
        {
            equal(left_a, right_a) && equal(left_b, right_b)
        }
        _ if load_operand(left).is_some() && load_operand(right).is_some() => {
            selected_read_values_equal(left, right, assumptions)
        }
        _ => false,
    }
}

/// A borrowed operand or a locally constructed root, kept alive for a
/// memory equality query.
enum ResolutionOperand<'a> {
    Operand(MachineOperandView<'a>),
    Root(KernelTerm),
}

impl<'a> ResolutionOperand<'a> {
    /// Keep the exact carrier of literal bits. A float read still names
    /// its floating load kind, even at an integer observation.
    fn float_bits(view: crate::kernel::FloatOperandView<'a>) -> Self {
        use crate::kernel::{FloatOperandView, KernelFloatType, KernelTermNode};
        let FloatOperandView::Shared(root) = view.producer();
        let format = view.format();
        let carrier = match format {
            KernelFloatType::Float32 => MachineIntegerType::Int32,
            KernelFloatType::Float64 => MachineIntegerType::UInt64,
        };
        match root.node() {
            KernelTermNode::ImportedScalar(input) => Self::Root(input.retained_word_at(carrier)),
            KernelTermNode::FloatRead(read) => {
                Self::Root(read.scalar_operand(carrier, format.load_kind()))
            }
            KernelTermNode::FloatLiteral { carrier, bits } => {
                Self::Root(KernelTerm::written_machine_literal(*carrier, *bits))
            }
            KernelTermNode::Variable(variable) => Self::Root(KernelTerm::variable(
                crate::kernel::KernelType::Program(carrier.program_type()),
                *variable,
            )),
            // Composite float producers keep their guards, bindings and
            // argument carriers at the word observation.
            KernelTermNode::FloatBinary { .. }
            | KernelTermNode::FloatNegate { .. }
            | KernelTermNode::FloatCall(_)
            | KernelTermNode::FloatConvert { .. }
            | KernelTermNode::If { .. }
            | KernelTermNode::Match(_) => Self::Root(KernelTerm::from_written_word_slot(
                carrier,
                crate::kernel::WrittenWordSlot::Float(root.clone()),
            )),
            _ => unreachable!("expected a floating producer"),
        }
    }

    fn view(&self) -> MachineOperandView<'_> {
        match self {
            Self::Operand(operand) => *operand,
            Self::Root(root) => MachineOperandView::Shared(root),
        }
    }
}

/// Compare the bits of like-format floats at the same memory resolution
/// boundary for retained outcomes and program values.
pub(in crate::kernel) fn float_values_equal_for_memory_resolution(
    left: crate::kernel::FloatOperandView<'_>,
    right: crate::kernel::FloatOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    use crate::kernel::FloatOperandView;
    if left.format() != right.format() {
        return false;
    }
    if matches!((left, right), (FloatOperandView::Shared(a), FloatOperandView::Shared(b)) if a == b)
    {
        return true;
    }
    let [a, b] = [left, right].map(ResolutionOperand::float_bits);
    bitvector_operands_proven_equal_for_memory_resolution(a.view(), b.view(), assumptions)
}

/// Additive equality cancellation over operand views.
fn operand_equality_after_additive_cancellation<'a>(
    left: MachineOperandView<'a>,
    right: MachineOperandView<'a>,
) -> Option<(ResolutionOperand<'a>, ResolutionOperand<'a>)> {
    use ResolutionOperand::{Operand, Root};
    let sum = |operand: MachineOperandView<'a>| match operand.binary() {
        Some((format, crate::kernel::MachineBinaryOp::Add, [base, addend]))
            if matches!(
                format,
                crate::kernel::MachineIntegerType::Int32
                    | crate::kernel::MachineIntegerType::UInt32
            ) =>
        {
            Some((format, base, addend))
        }
        _ => None,
    };
    let zero = |format| Root(KernelTerm::written_machine_literal(format, 0));
    if let (
        Some((left_format, left_base, left_addend)),
        Some((right_format, right_base, right_addend)),
    ) = (sum(left), sum(right))
        && left_format == right_format
    {
        for ((left_kept, left_other), (right_kept, right_other)) in [
            ((left_base, left_addend), (right_base, right_addend)),
            ((left_base, left_addend), (right_addend, right_base)),
            ((left_addend, left_base), (right_base, right_addend)),
            ((left_addend, left_base), (right_addend, right_base)),
        ] {
            if same_operand(left_kept, right_kept) {
                return Some((Operand(left_other), Operand(right_other)));
            }
        }
    }
    if let Some((format, base, addend)) = sum(left) {
        if same_operand(base, right) {
            return Some((Operand(addend), zero(format)));
        }
        if same_operand(addend, right) {
            return Some((Operand(base), zero(format)));
        }
    }
    if let Some((format, base, addend)) = sum(right) {
        if same_operand(left, base) {
            return Some((zero(format), Operand(addend)));
        }
        if same_operand(left, addend) {
            return Some((zero(format), Operand(base)));
        }
    }
    None
}

/// The memory-resolution value rules over retained operands. Only selected
/// read leaves enter the native state machinery; arithmetic stays shared.
/// Int32 endpoints admit the recorded equality class and direct evidence
/// for two selected reads. Recursive arithmetic, load and offset checks
/// share the same numeric keys and cycle guard as other word queries.
pub(in crate::kernel) fn int32_operand_values_equal_for_memory_resolution(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let _scope = assumptions.enter_id_scope();
    (left.written_read_parts().is_some()
        && right.written_read_parts().is_some()
        && crate::kernel::api::atomic_loads_equal_along_memory_derivations(left, right))
        || assumptions.int32_values_known_equal_views(left, right)
        || bitvector_operands_proven_equal_for_memory_resolution(left, right, assumptions)
}

pub(in crate::kernel) fn machine_values_equal_for_memory_resolution(
    format: crate::kernel::MachineIntegerType,
    left: crate::kernel::MachineOperandView<'_>,
    right: crate::kernel::MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    use crate::kernel::MachineIntegerType as T;
    match format {
        T::Int128 | T::UInt128 => return false,
        T::Int32 => {
            return int32_operand_values_equal_for_memory_resolution(left, right, assumptions);
        }
        _ => {}
    }
    // A 32-bit word is decided by its class first, as an `int32` word is:
    // a stated equality joins the two classes, so the answer needs no walk
    // of either word. A false answer is unknown and the rules below run.
    if format == T::UInt32 && assumptions.equality_graph.are_int32_equal(left, right) {
        return true;
    }
    if matches!(format, T::Int64 | T::UInt64)
        && [left, right].into_iter().all(|operand| {
            crate::kernel::equality_graph::graph_word_read_parts(
                crate::kernel::CarrierWidth::Bits64,
                operand,
            )
            .is_some()
        })
        && assumptions.equality_graph.are_uint64_equal(left, right)
    {
        return true;
    }
    // The remaining graph and memory queries read the written words; a
    // generic scalar or call argument lends its original word.
    let (left, right) = (left.written_input_view(), right.written_input_view());
    (matches!(format, T::Int64 | T::UInt64)
        && assumptions.equality_graph.are_uint64_equal(left, right))
        || bitvector_operands_proven_equal_for_memory_resolution(left, right, assumptions)
}

/// [`program_values_proven_equal_for_memory_resolution`] over retained
/// values: one field identity, integer words through their operand views and
/// pointers through their written pointers. Only a carrier with no root view
/// here (`void`, floats) is compared in its native form.
pub(in crate::kernel) fn retained_program_values_proven_equal_for_memory_resolution(
    left: &crate::kernel::RetainedProgramValue,
    right: &crate::kernel::RetainedProgramValue,
    assumptions: &PureFactContext,
) -> bool {
    if left.storage_key() == right.storage_key() {
        return true;
    }
    // A resource index observes an integer's numeric value, as the native
    // comparison of `numeric_value()`s does.
    let (left, right) = (left.numeric_value(), right.numeric_value());
    let (left, right) = (left.value(), right.value());
    if let (Some((left_format, left)), Some((right_format, right))) =
        (left.written_machine(), right.written_machine())
    {
        return left_format == right_format
            && machine_values_equal_for_memory_resolution(left_format, left, right, assumptions);
    }
    if let (Some(left), Some(right)) = (left.pointer(), right.pointer()) {
        return assumptions.pointer_provenance_match(left, right)
            && pointers_proven_equal_for_memory_resolution(
                left.address(),
                right.address(),
                assumptions,
            );
    }
    program_values_proven_equal_for_memory_resolution(&left.native(), &right.native(), assumptions)
}

pub(in crate::kernel) fn program_values_proven_equal_for_memory_resolution(
    left: &ProgramValue,
    right: &ProgramValue,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return true;
    }
    if let (Some((left_format, left)), Some((right_format, right))) = (
        left.written_integer_operand(),
        right.written_integer_operand(),
    ) {
        return left_format == right_format
            && machine_values_equal_for_memory_resolution(left_format, left, right, assumptions);
    }
    match (left, right) {
        (ProgramValue::Void, ProgramValue::Void) => true,
        (ProgramValue::Float32(_), ProgramValue::Float32(_))
        | (ProgramValue::Float64(_), ProgramValue::Float64(_)) => {
            float_values_equal_for_memory_resolution(
                crate::kernel::FloatOperandView::from_value(left).unwrap(),
                crate::kernel::FloatOperandView::from_value(right).unwrap(),
                assumptions,
            )
        }
        (ProgramValue::Pointer(left), ProgramValue::Pointer(right)) => {
            assumptions.pointer_provenance_match(left, right)
                && pointers_proven_equal_for_memory_resolution(
                    left.address(),
                    right.address(),
                    assumptions,
                )
        }
        _ => false,
    }
}

/// The only `local:` block a state comparison with **no load pointer** may
/// drop before comparing.
///
/// [`memories_proven_equal_for_memory_resolution`] and its certification twin
/// `memories_definitionally_equal` are whole-state equalities. They are
/// handed no pointer, so they cannot ask
/// [`AddressBase::observable_by_load`] which cells a particular read could
/// see, and both used to drop every cell and block spelled `local:` instead.
/// That is the withdrawn `Symbolic` exception of `observable_by_load` with the
/// sides swapped: instead of claiming an unresolved load reads only its own
/// block, it claims no automatic object is memory such a load reads.
/// `int32* echo(int32* p) { return p; } … q = echo(&x); x = 1;` refutes it —
/// `q` *is* `&x`, so two states differing only in `local:x` are two
/// different states for a read through `q`
/// (`mdtests/an_unresolved_pointer_sees_the_store_to_a_local.md` is the false
/// theorem the pointer-aware spelling of the same shortcut admitted).
///
/// What survives is the half of the claim that needs no pointer. An automatic
/// object whose address no function in this session's sources ever forms is
/// not memory any pointer value in the program designates, so *no* load
/// anywhere can tell two states apart by it. That is
/// [`crate::kernel::primitives::block_is_never_address_taken_local`], whose
/// soundness argument lives on that function; it is a property of the whole
/// program's source rather than of one proof path, which is exactly why a
/// comparison may spend it with neither a pointer nor a fact context — the
/// same reason the two naming walks may.
///
/// The object read under **its own name** is a different question, and not
/// this filter's to answer. A scalar local's program-visible value lives in
/// the `LocalEnvironment` binding, which the callers of these two
/// comparisons either compare exactly as part of `ExecutionState` equality or do not
/// ask about at all (an effect chain's two endpoints). A caller that needs the
/// slot cell itself compares `ExecutionState::local_cell_values` beside the memory,
/// as `function_entry_representation_states_match` does.
///
/// Cost: one registry lookup on a name of bounded length.
pub(in crate::kernel) fn local_block_no_pointer_can_reach(block: &AddressBase) -> bool {
    crate::kernel::primitives::block_is_never_address_taken_local(block)
}

pub(in crate::kernel) fn memories_proven_equal_for_memory_resolution(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return true;
    }
    if !left
        .blocks
        .iter()
        .filter(|(block, _)| !local_block_no_pointer_can_reach(block))
        .eq(right
            .blocks
            .iter()
            .filter(|(block, _)| !local_block_no_pointer_can_reach(block)))
    {
        return false;
    }
    if left.forgotten.ended_local_blocks != right.forgotten.ended_local_blocks {
        return false;
    }
    // The cell comparison below reads an entry neither side holds as
    // agreement, which holds only between maps over one underlying state
    // (see `state_objects_agree`).
    if left.forgotten.forgotten_from != right.forgotten.forgotten_from
        || left.forgotten.join_inputs != right.forgotten.join_inputs
    {
        return false;
    }
    left.cells
        .keys()
        .chain(right.cells.keys())
        .filter(|pointer| !local_block_no_pointer_can_reach(&pointer.base))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .all(|pointer| {
            let left_value = left.known_value(pointer);
            let right_value = right.known_value(pointer);
            match (&left_value, &right_value) {
                (Some(left), Some(right)) => {
                    program_values_proven_equal_for_memory_resolution(left, right, assumptions)
                }
                (None, None) => true,
                _ => {
                    // Cell by cell: the access compared is the materialized
                    // four-byte cell itself; the bytes above it are other
                    // cells this walk compares on their own.
                    let cell_bytes = LoadKind::Int32.byte_width();
                    memory_has_materialized_load_from(
                        left,
                        right,
                        pointer,
                        cell_bytes.into(),
                        assumptions,
                    ) || memory_has_materialized_load_from(
                        right,
                        left,
                        pointer,
                        cell_bytes.into(),
                        assumptions,
                    )
                }
            }
        })
        && left
            .union_cells
            .keys()
            .chain(right.union_cells.keys())
            .filter(|(pointer, _)| !local_block_no_pointer_can_reach(&pointer.base))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .all(|(pointer, value_type)| {
                match (
                    left.union_cells.get(&(pointer.clone(), *value_type)),
                    right.union_cells.get(&(pointer.clone(), *value_type)),
                ) {
                    (Some(left), Some(right)) => program_values_proven_equal_for_memory_resolution(
                        left.native(),
                        right.native(),
                        assumptions,
                    ),
                    (None, None) => true,
                    _ => false,
                }
            })
}

/// Transport a fact using the producer's selected point and written cell.
/// A non-borrowable producer still uses the existing written read lookup.
pub(in crate::kernel) fn memory_operand_reads_equal_for_fact_transport(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    with_fact_transport_read(left, |left| {
        with_fact_transport_read(right, |right| {
            memory_read_parts_equal_for_fact_transport(left, right, assumptions)
        })
    })
}

fn with_fact_transport_read(
    operand: MachineOperandView<'_>,
    check: impl FnOnce(crate::kernel::memory_history::AtomicReadParts<'_>) -> bool,
) -> bool {
    if let Some(parts) = operand.written_read_parts() {
        return check(parts);
    }
    operand
        .variable()
        .and_then(crate::kernel::eval::registered_load_read_for_variable)
        .is_some_and(|read| check(read.written_read_parts()))
}

fn memory_read_parts_equal_for_fact_transport(
    (left_memory, left_pointer, left_kind): crate::kernel::memory_history::AtomicReadParts<'_>,
    (right_memory, right_pointer, right_kind): crate::kernel::memory_history::AtomicReadParts<'_>,
    assumptions: &PureFactContext,
) -> bool {
    left_kind == right_kind
        && (pointers_proven_equal_for_memory_resolution(left_pointer, right_pointer, assumptions)
            || left_pointer.base == right_pointer.base
                && assumptions
                    .has_pointer_offset_state_fact(&left_pointer.offset, &right_pointer.offset))
        && memory_states_match_for_resolution(
            &left_memory.seen_memory(),
            &right_memory.seen_memory(),
            left_pointer,
            read_pair_access_width(left_memory, right_memory, left_pointer, left_kind),
            assumptions,
        )
}

#[test]
fn fact_transport_keeps_selected_read_descriptors_cold() {
    use crate::kernel::{KernelMemoryRead, KernelTermExport, VerificationSession};

    let _session = VerificationSession::enter();
    let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
    let cell = Address::symbolic(Variable(896_316));
    let other = Address::symbolic(Variable(896_317));
    let signed = KernelMemoryRead::at(point.clone(), &cell)
        .scalar_operand(MachineIntegerType::Int32, LoadKind::Int32);
    let wrong_kind = KernelMemoryRead::at(point.clone(), &cell)
        .scalar_operand(MachineIntegerType::UInt32, LoadKind::UInt32);
    let unrelated = KernelMemoryRead::at(point.clone(), &other)
        .scalar_operand(MachineIntegerType::Int32, LoadKind::Int32);
    let assumptions = PureFactContext::new();
    let before = KernelTermExport::machine_export_count();
    for (right, expected) in [(&signed, true), (&wrong_kind, false), (&unrelated, false)] {
        assert_eq!(
            memory_operand_reads_equal_for_fact_transport(
                MachineOperandView::Shared(&signed),
                MachineOperandView::Shared(right),
                &assumptions,
            ),
            expected,
        );
        assert!(!right.has_cached_machine_leaf());
    }
    let variable = crate::kernel::eval::mint_load_variable_at(
        &point,
        &cell,
        LoadKind::Int32,
        &point,
        LoadKind::Int32.byte_width(),
    );
    let named = crate::kernel::test_terms::int32_var(variable);
    for (right, expected) in [(&signed, true), (&wrong_kind, false), (&unrelated, false)] {
        assert_eq!(
            memory_operand_reads_equal_for_fact_transport(
                MachineOperandView::Shared(&named),
                MachineOperandView::Shared(right),
                &assumptions,
            ),
            expected,
        );
        assert!(!right.has_cached_machine_leaf());
    }
    assert!(!named.has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

#[test]
fn exact_displacements_prove_only_the_recorded_index_pair() {
    use crate::kernel::{
        KernelTermExport, StoredConditionTerm, VerificationSession, test_terms as roots,
    };
    let _session = VerificationSession::enter();
    let i = roots::int32_variable(1_049_991);
    let j = roots::int32_variable(1_049_992);
    let sum = roots::int32_add(i, j.clone());
    let negative = roots::int32_literal(u32::MAX);
    let exports = KernelTermExport::machine_export_count();
    let holds = |left: &KernelTerm, context: &PureFactContext| {
        equal_by_exact_index_offset(roots::view(left), roots::view(&negative), context)
    };
    for width in [1, 4, 8] {
        let offset = roots::scaled_int32_root(sum.clone(), width);
        let recorded =
            StoredConditionTerm::address_offset_equal(&offset, &AddressOffset::constant(-width));
        let context = PureFactContext::new().assume_condition_field(recorded, true);
        assert_eq!(holds(&sum, &context), width != 8);
        assert!(!holds(&j, &context));
        assert!(!holds(&sum, &PureFactContext::new()));
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

/// Structural state equality needs positive evidence that the selected
/// reads agree: the touch index at each read's point names one version of
/// the cell, or shows it holding one value. A state comparison is not
/// preservation: a store between the points may leave equal cell maps.
/// Naming projections use their registered source state, without
/// discovering any older source by walking history.
pub(in crate::kernel) fn loads_lack_recorded_equality(
    left: &ProgramPoint,
    right: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> bool {
    if crate::kernel::api::with_extended_dag_bridging(|| {
        crate::kernel::api::touch_load_equality(left, right, pointer, kind)
    })
    .is_some()
    {
        return false;
    }
    let left_source = canonical_load_projection_source(&left.seen_memory(), pointer);
    let right_source = canonical_load_projection_source(&right.seen_memory(), pointer);
    !(left_source.is_some() || right_source.is_some())
        || left_source.as_ref().unwrap_or(&left.seen_memory())
            != right_source.as_ref().unwrap_or(&right.seen_memory())
}

/// Gate structural comparisons of load terms on positive recorded evidence.
/// Stated equalities use the fact graph independently of this gate.
pub(in crate::kernel) fn load_equality_lacks_recorded_evidence(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> bool {
    with_fact_transport_read(left, |(left_point, left_pointer, left_kind)| {
        with_fact_transport_read(right, |(right_point, right_pointer, right_kind)| {
            left_pointer != right_pointer
                || left_kind != right_kind
                || loads_lack_recorded_equality(left_point, right_point, left_pointer, left_kind)
        })
    })
}

/// How many bytes two reads of one kind at one address access: the wider of
/// the widths their producers recorded, so the comparison covers both.
pub(in crate::kernel) fn read_pair_access_width(
    left: &ProgramPoint,
    right: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> AccessExtent {
    kind.access_extent(
        crate::kernel::load_term_access_width_at(left, pointer, kind).max(
            crate::kernel::load_term_access_width_at(right, pointer, kind),
        ),
    )
}

/// Whether the two states hold one value for the read of `load_bytes`
/// bytes at `pointer`; the caller takes the width from the reads it compares.
fn memory_states_match_for_resolution(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
    load_bytes: AccessExtent,
    assumptions: &PureFactContext,
) -> bool {
    if memories_match_for_pointer_load(left, right, pointer) {
        return true;
    }
    if canonical_memory_for_pointer_load(left, pointer)
        == canonical_memory_for_pointer_load(right, pointer)
    {
        return true;
    }
    if pointer.base.is_local_block() {
        return false;
    }
    let Some(_query) = ResolutionQueryGuard::enter(ResolutionQuery::StatesMatch(
        super::intern_memory_ref(left),
        super::intern_memory_ref(right),
        pointer.clone(),
    )) else {
        return false;
    };
    if memory_has_materialized_load_from(left, right, pointer, load_bytes, assumptions)
        || memory_has_materialized_load_from(right, left, pointer, load_bytes, assumptions)
    {
        return true;
    }
    if !state_objects_agree(left, right, pointer) {
        return false;
    }

    // Slots of a run at a constant gap from the load that clears its bytes
    // are other addresses by arithmetic, as for
    // `memories_match_for_pointer_load_under_assumptions`; spelling each of
    // them out would cost the run's whole length.
    let differing = crate::instrumentation::measure_operation(
        "kernel",
        "resource context equality",
        "state comparison: differing cells",
        || left.differing_cell_pointers_meeting_load(right, pointer, load_bytes),
    );
    differing
        .into_iter()
        .filter(|cell_pointer| cell_is_observable_by_load(cell_pointer, pointer))
        .all(|cell_pointer| {
            differing_cell_bytes_miss_the_load(
                left,
                right,
                &cell_pointer,
                pointer,
                load_bytes,
                assumptions,
            ) && pointers_proven_distinct_for_memory_resolution(&cell_pointer, pointer, assumptions)
        })
}

/// How many bytes a cell holding this value occupies.
///
/// A cell that is only a union view, or one holding `Void`, has no value width
/// to read and stands in the widest scalar: over-stating a width can only
/// shrink the separated set.
pub(in crate::kernel) fn cell_access_byte_width(value: &ProgramValue) -> u32 {
    nonzero_cell_access_width(value.byte_width())
}

pub(in crate::kernel) fn nonzero_cell_access_width(bytes: u32) -> u32 {
    match bytes {
        0 => crate::kernel::resource_tracker::widest_scalar_access_bytes(),
        bytes => bytes,
    }
}

/// How wide the cell the two states differ on is, in bytes.
///
/// The width comes from the value the cell holds, on whichever side holds
/// one, and from the wider of the two where both do and disagree: the entry
/// has to cover every byte either state keeps there. A cell that is only a
/// union view, or one holding `Void`, has no value width to read here and
/// stands in the widest scalar — over-stating a width can only shrink the
/// separated set.
pub(in crate::kernel) fn differing_cell_byte_width(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    cell_pointer: &Address,
) -> u32 {
    let stored_width = |memory: &SymbolicMemory| {
        memory
            .cells
            .get(cell_pointer)
            .map(|value| value.byte_width())
            .filter(|bytes| *bytes > 0)
    };
    stored_width(left)
        .into_iter()
        .chain(stored_width(right))
        .max()
        .unwrap_or_else(crate::kernel::resource_tracker::widest_scalar_access_bytes)
}

/// Whether the address ladder may answer for this differing cell at all.
///
/// The ladder below it decides whether the cell's *address* is a different
/// address from the load's. That is not the question these comparisons are
/// asking: they are deciding whether the two states hold the same value
/// for this load, and a cell at `p + 1` holding one byte is a different
/// address from `p` while being the second byte a four-byte read there
/// returns. Only where the bytes are shown separate may the ladder stand in
/// for them; provable overlap and an unknown gap both mean the states are
/// not shown to agree.
pub(in crate::kernel) fn differing_cell_bytes_miss_the_load(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    cell_pointer: &Address,
    load_pointer: &Address,
    load_bytes: AccessExtent,
    assumptions: &PureFactContext,
) -> bool {
    let misses = |cell: crate::kernel::AccessExtent| {
        access_byte_overlap(cell_pointer, cell, load_pointer, load_bytes, assumptions)
            == AccessByteOverlap::Separate
    };
    // A value of abstract type covers its whole object, which no width states.
    misses(differing_cell_byte_width(left, right, cell_pointer).into())
        && [left, right]
            .iter()
            .filter_map(|memory| memory.cells.get(cell_pointer))
            .map(|value| crate::kernel::assumptions::access_extent_of_value(&value))
            .filter(|extent| extent.bytes().is_none())
            .all(misses)
}

/// The filter the three "do these states agree about this load" comparisons
/// — [`memory_states_match_for_resolution`],
/// [`memories_match_for_pointer_load_bounded_alias`] and
/// [`memories_match_for_pointer_load_under_assumptions`] — apply to the cells
/// the two states differ on, before asking whether each one is separate
/// from the load.
///
/// It is [`AddressBase::observable_by_load`] — the same filter the rest of
/// the load-framing routes use — and this note exists because it used to be
/// `!cell.block.is_local_block()`, a block-name shortcut that dropped
/// every differing `local:` cell from the comparison without asking anything.
///
/// The shortcut's implicit claim was that a load the caller cannot resolve to
/// a named object never reads one of this function's own automatic objects.
/// That is the same claim the `Symbolic` exception in `observable_by_load`
/// used to make, and it is false in the same way: `&x` may be passed to a
/// callee and come back as the callee's result, so a `Symbolic` pointer can
/// designate exactly the local a later statement stores to. With the shortcut
/// in place, two states that differed only in `local:x` were declared to
/// agree about a load through such a pointer, and `q[0] == 5` survived
/// `x = 1` with `q == &x`
/// (`mdtests/an_unresolved_pointer_sees_the_store_to_a_local.md`, and
/// `mdtests/returned_pointer_to_a_caller_local_may_alias_it.md` for the same
/// C with the equality stated). A store to a *global* was never skipped,
/// which is the difference that made the local case the surviving one.
///
/// Nothing is lost where the shortcut was sound. A load pointer in a `local:`
/// block is refused by each of the three before they reach here; for every
/// other spelling the program can write a store through —
/// `ExternalArgument`, `ExternalObject`, another `Concrete` block, `Heap`,
/// `Temporary` — `AddressBase::proven_distinct` separates it from a `local:`
/// block, so those cells are answered `true` on the first rung of the
/// distinctness ladder instead of being skipped. What the filter keeps is
/// exactly the set of cells whose block the kernel cannot tell apart from the
/// load's, which is the set the comparison exists to decide.
fn cell_is_observable_by_load(cell_pointer: &Address, load: &Address) -> bool {
    cell_pointer.base.observable_by_load(&load.base)
}

/// Whether the three assumption-carrying comparisons agree about the
/// *objects* the two states hold, as against the values in their cells:
/// each block's size, and which automatic blocks have had their lifetimes
/// ended.
///
/// The cell filter beside this one was corrected to
/// [`cell_is_observable_by_load`]; this one was left as the same block-name
/// shortcut, `!block.is_local_block()`, and it makes the same claim about
/// a different map. A block's size is what says the object is there and how
/// big it is, so two states that disagree about a local's size or
/// liveness disagree about the object a load through a pointer that may
/// designate it reads — and `&a` may be handed to a callee and come back as
/// its result, so "the load's pointer is not spelled `local:`" does not mean
/// the load misses every local.
///
/// The filter is now [`local_block_no_pointer_can_reach`], the one
/// [`memories_proven_equal_for_memory_resolution`] spends in the same place: a
/// local whose address is never taken anywhere in the program is not memory
/// any pointer value designates, so no load can tell two states apart by
/// it. That is a property of the whole program's source, which is why it may
/// be spent with neither a pointer nor a fact context. Every other local stays
/// in the comparison.
fn state_objects_agree(left: &SymbolicMemory, right: &SymbolicMemory, pointer: &Address) -> bool {
    let reachable = |block: &AddressBase| !local_block_no_pointer_can_reach(block);
    // Every caller goes on to compare the two cell maps and treats an entry
    // neither side holds as agreement. That reading is only valid between
    // maps layered over one underlying state: a cell map is knowledge about
    // the state its forget mark names, and a store whose cell was later
    // forgotten leaves no entry on either side for a difference to show.
    // `memories_match_for_pointer_load` asks the same question first for the
    // same reason; two states with different marks are related by the
    // recorded history or not at all.
    left.forgotten.forgotten_from == right.forgotten.forgotten_from
        && left.forgotten.join_inputs == right.forgotten.join_inputs
        && left
            .blocks
            .iter()
            .filter(|(block, _)| reachable(block))
            .eq(right.blocks.iter().filter(|(block, _)| reachable(block)))
        && retirements_agree_for_load(left, right, pointer)
}

/// Whether the two states agree about which automatic objects the load may
/// reach have had their lifetimes ended.
///
/// None of the four "do these states agree about this load" comparisons
/// looked at this map. Once a retired block's cells are gone the tombstone is
/// the only record that its lifetime ended, and a load through a stale alias
/// is exactly the load these comparisons are asked about;
/// `memories_proven_equal_for_memory_resolution`, `SymbolicMemory`'s own `eq` and
/// `read_region_identity` all compare it.
///
/// Two exclusions, both sound, and each catches what the other does not: this
/// load's block is proven distinct from that object, or *no* pointer value in
/// the program designates it.
fn retirements_agree_for_load(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
) -> bool {
    left.forgotten
        .ended_local_blocks
        .symmetric_difference(&right.forgotten.ended_local_blocks)
        .into_iter()
        .all(|block| {
            !block.observable_by_load(&pointer.base) || local_block_no_pointer_can_reach(block)
        })
}

/// Whether the two states agree at `pointer` for a question that names no
/// read, such as loadability: the access there is taken at the widest scalar.
pub(in crate::kernel) fn memory_states_proven_equal_at_pointer(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> bool {
    memory_states_proven_equal_for_read(
        left,
        right,
        pointer,
        crate::kernel::resource_tracker::widest_scalar_access_bytes(),
        assumptions,
    )
}

/// Whether the two states agree about the read of `load_bytes` bytes at
/// `pointer`.
pub(in crate::kernel) fn memory_states_proven_equal_for_read(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
    load_bytes: impl Into<AccessExtent>,
    assumptions: &PureFactContext,
) -> bool {
    let load_bytes = load_bytes.into();
    memory_states_match_for_resolution(left, right, pointer, load_bytes, assumptions)
}

fn memory_has_materialized_load_from(
    source: &SymbolicMemory,
    materialized: &SymbolicMemory,
    pointer: &Address,
    load_bytes: AccessExtent,
    assumptions: &PureFactContext,
) -> bool {
    let Some(ProgramValue::Int32(word)) = materialized.known_value(pointer) else {
        return false;
    };
    let Some((retained_state, load_pointer, LoadKind::Int32)) =
        crate::kernel::MachineOperandView::Shared(word.operand_root()).written_read_parts()
    else {
        return false;
    };
    // The cell holds four bytes of the source; it answers for the read at
    // this address only when the read is no wider.
    load_bytes.bytes().is_some_and(|bytes| bytes <= 4)
        && pointers_proven_equal_for_memory_resolution(load_pointer, pointer, assumptions)
        && memory_states_match_for_resolution(
            source,
            retained_state.seen_memory().memory(),
            pointer,
            load_bytes,
            assumptions,
        )
}

pub(in crate::kernel) fn pointer_offsets_with_common_base_proven_distinct(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let Some(condition) = pointer_offsets_with_common_base_distinctness_condition(left, right)
    else {
        return false;
    };
    assumptions.decide_boolean_operand(condition.producer_view()) == Some(false)
}

/// The exact scalar equality whose falsity proves two same-block pointers
/// with one structurally shared additive base are distinct.
///
/// Keeping this cancellation witness separate lets a proof-producing caller
/// retain the selected local obligation instead of repeating the alias
/// search when it later validates a memory-DAG edge.
pub(in crate::kernel) fn pointer_offsets_with_common_base_distinctness_condition(
    left: &Address,
    right: &Address,
) -> Option<StoredConditionTerm> {
    let (left_index, right_index) = common_base_index_offsets(left, right)?;
    if let (Some(left), Some(right)) = (left_index.as_const(), right_index.as_const()) {
        return Some(StoredConditionTerm::constant(left == right));
    }
    let (left_index, right_index, _) = element_indices_of(&left_index, &right_index)?;
    Some(crate::kernel::assumptions::index_comparison(
        CompareRelation::Equal,
        left_index.operand_view(),
        right_index.operand_view(),
    ))
}

/// The element indices the common-base ladder compares, counted in the
/// element width they share.
///
/// A caller that needs more than "are these two addresses different" — how
/// many bytes apart they are, or which of them is the lower — needs the
/// indices themselves, not just the equality built from them. The byte
/// question a store hop actually asks is one of those callers: an address
/// ladder proving the indices differ guarantees a gap of one element, and
/// whether one element is enough depends on how wide the two accesses are.
pub(in crate::kernel) fn common_base_element_indices(
    left: &Address,
    right: &Address,
) -> Option<(SharedMachineIntegerTerm, SharedMachineIntegerTerm, u32)> {
    let (left_index, right_index) = common_base_index_offsets(left, right)?;
    element_indices_of(&left_index, &right_index)
}

/// Two element indices a store compares to keep a cached cell, and the
/// machine format of the comparison it reads.
pub(in crate::kernel) struct StoreElementIndices {
    pub(in crate::kernel) left: SharedMachineIntegerTerm,
    pub(in crate::kernel) right: SharedMachineIntegerTerm,
    /// `Int32` for 32-bit scaled indices; `Int64` or `UInt64` for 64-bit
    /// scaled indices of that signedness.
    pub(in crate::kernel) format: MachineIntegerType,
}

impl StoreElementIndices {
    /// The comparison `left relation right` (or `right relation left` when
    /// `swapped`) in the indices' own format: the key of the exact fact the
    /// store reads. An `int32` pair is compared as the Integer values of its
    /// two words, as `index_comparison` builds it; a 64-bit pair as the
    /// retained comparison its stated fact lowers to, such as
    /// `((n - 1) as uint64) != 0`.
    pub(in crate::kernel) fn comparison(
        &self,
        relation: CompareRelation,
        swapped: bool,
    ) -> crate::kernel::StoredConditionTerm {
        let (left, right) = if swapped {
            (&self.right, &self.left)
        } else {
            (&self.left, &self.right)
        };
        if self.format == MachineIntegerType::Int32 {
            return crate::kernel::assumptions::index_comparison(
                relation,
                left.operand_view(),
                right.operand_view(),
            );
        }
        crate::kernel::machine_integer::comparison::condition_for_operand_views(
            self.format,
            relation,
            [left.operand_view(), right.operand_view()],
        )
    }
}

/// The element indices of two addresses with a common base, in the format a
/// store compares them: the `int32` indices of [`common_base_element_indices`],
/// or two 64-bit scaled indices of one element width and one signedness, one
/// of which may instead be a constant offset of whole elements (`q[0]`
/// against `q[n - 1]` for a `size_t n`). A mixed 32/64-bit pair, a pair of
/// different signedness or width, or a constant the index format cannot hold
/// has none. This reads the two offsets' structure only.
pub(in crate::kernel) fn common_base_store_indices(
    left: &Address,
    right: &Address,
) -> Option<StoreElementIndices> {
    let (left_index, right_index) = common_base_index_offsets(left, right)?;
    if let Some((left, right, _)) = element_indices_of(&left_index, &right_index) {
        return Some(StoreElementIndices {
            left,
            right,
            format: MachineIntegerType::Int32,
        });
    }
    wide_element_indices_of(&left_index, &right_index)
}

fn wide_element_indices_of(
    left: &AddressOffset,
    right: &AddressOffset,
) -> Option<StoreElementIndices> {
    let scaled = |offset: &AddressOffset| match offset.view() {
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned,
        } if byte_width > 0 => Some((index, byte_width, unsigned)),
        _ => None,
    };
    let format = |unsigned: bool| {
        if unsigned {
            MachineIntegerType::UInt64
        } else {
            MachineIntegerType::Int64
        }
    };
    // A constant offset of whole elements is that element's index, in the
    // format of the scaled index beside it.
    let constant = |offset: &AddressOffset, width: i64, unsigned: bool| {
        let OffsetView::Constant(bytes) = offset.view() else {
            return None;
        };
        if bytes % width != 0 {
            return None;
        }
        let index = bytes / width;
        let bits = if unsigned {
            u64::try_from(index).ok()?
        } else {
            index as u64
        };
        Some(literal_operand(format(unsigned), bits.into()))
    };
    let (left, right, unsigned) = match (scaled(left), scaled(right)) {
        (Some((left, left_width, left_unsigned)), Some((right, right_width, right_unsigned)))
            if left_width == right_width && left_unsigned == right_unsigned =>
        {
            (left, right, left_unsigned)
        }
        (Some((index, width, unsigned)), None) => {
            (index, constant(right, width, unsigned)?, unsigned)
        }
        (None, Some((index, width, unsigned))) => {
            (constant(left, width, unsigned)?, index, unsigned)
        }
        _ => return None,
    };
    Some(StoreElementIndices {
        left,
        right,
        format: format(unsigned),
    })
}

/// Convert a cancelled index pair into element indices of their common
/// width. A constant that is not a whole number of elements has no element
/// index, which is how an address sitting part-way into an element declines
/// the ladder rather than rounding itself onto an element boundary.
fn element_indices_of(
    left_index: &AddressOffset,
    right_index: &AddressOffset,
) -> Option<(SharedMachineIntegerTerm, SharedMachineIntegerTerm, u32)> {
    let element_width = common_pointer_offset_element_width(left_index, right_index)?;
    let left = shared_element_index_from_offset(left_index, element_width)?;
    let right = shared_element_index_from_offset(right_index, element_width)?;
    Some((left, right, element_width))
}

/// Cancel a structurally identical additive base from two same-block offsets
/// and return what remains on each side.
pub(in crate::kernel) fn common_base_index_offsets(
    left: &Address,
    right: &Address,
) -> Option<(AddressOffset, AddressOffset)> {
    if left.base != right.base {
        return None;
    }
    let zero = AddressOffset::constant(0);
    let (left, right) = (&left.offset, &right.offset);
    // Cancel a structurally identical additive base before comparing indices.
    // This also avoids expanding memory-derived bases during alias checks.
    let index_pair = match (left.view(), right.view()) {
        (OffsetView::Add(left_base, left_index), OffsetView::Add(right_base, right_index))
            if left_base == right_base =>
        {
            Some((left_index, right_index))
        }
        (OffsetView::Add(left_base, left_index), OffsetView::Add(right_base, right_index))
            if left_base == right_index =>
        {
            Some((left_index, right_base))
        }
        (OffsetView::Add(left_base, left_index), OffsetView::Add(right_base, right_index))
            if left_index == right_base =>
        {
            Some((left_base, right_index))
        }
        (OffsetView::Add(left_base, left_index), OffsetView::Add(right_base, right_index))
            if left_index == right_index =>
        {
            Some((left_base, right_base))
        }
        (OffsetView::Add(base, index), _) if base == right => Some((index, &zero)),
        (OffsetView::Add(index, base), _) if base == right => Some((index, &zero)),
        (_, OffsetView::Add(base, index)) if left == base => Some((&zero, index)),
        (_, OffsetView::Add(index, base)) if left == base => Some((&zero, index)),
        // Neither address adds anything to its block: the common base is
        // the block itself, and the whole offsets are the indices. This is
        // `p[i]` against `p[j]` for a pointer that is its own block, such as
        // one loaded from memory.
        (left_view, right_view)
            if !matches!(left_view, OffsetView::Add(..))
                && !matches!(right_view, OffsetView::Add(..)) =>
        {
            Some((left, right))
        }
        _ => None,
    };
    let (left_index, right_index) = index_pair?;
    Some((left_index.clone(), right_index.clone()))
}

/// Broader pointer proof search, including arithmetic and conditional facts.
/// Use `PureFactContext::pointers_known_equal` when only maintained equality
/// is wanted; memory resolution separately enforces its resource guards.
pub(in crate::kernel) fn pointers_proven_equal_by_reasoning(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    left == right
        || left.base == right.base
            && assumptions.decide_boolean_operand(
                StoredConditionTerm::address_offset_equal(&left.offset, &right.offset)
                    .producer_view(),
            ) == Some(true)
        || assumptions
            .decide_boolean_operand(StoredConditionTerm::address_equal(left, right).producer_view())
            == Some(true)
}

pub(in crate::kernel) fn memories_match_for_pointer_load(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
) -> bool {
    if left == right {
        return true;
    }
    if pointer.base.is_local_block() {
        return false;
    }

    // A cell map is knowledge layered over the state named by its forget
    // mark. Equal maps over different marks are not equal states: each may
    // have forgotten a different value at this very pointer. There is no
    // recorded history between the states handled by this matcher that
    // could recover that distinction later.
    //
    // Every comparison below is of the entries observable by the load, and
    // an entry in a block proven distinct from the load's is not observable,
    // so each side walks its candidate ranges (`AliasCandidates`) alone, in
    // the same order on both sides.
    let candidates = AliasCandidates::of_block(&pointer.base);
    left.forgotten.forgotten_from == right.forgotten.forgotten_from
        && left.forgotten.join_inputs == right.forgotten.join_inputs
        && observable_blocks_match_for_load(left, right, pointer, &candidates)
        && retirements_agree_for_load(left, right, pointer)
        && observable_heap_metadata_matches_for_load(left, right, pointer, &candidates)
        && observable_cells_match(&candidates, left, right, pointer)
        && observable_entries_match(
            &candidates,
            &left.union_cells,
            &right.union_cells,
            |(cell_pointer, _)| cell_pointer.base.observable_by_load(&pointer.base),
        )
}

/// [`observable_entries_match`] over the cells of two memories: their runs
/// compared whole ([`CellStore::observable_runs_match`]) and then their
/// concrete cells, or their logical maps where the runs do not pair up.
///
/// [`CellStore::observable_runs_match`]: crate::kernel::primitives::CellStore::observable_runs_match
fn observable_cells_match(
    candidates: &AliasCandidates,
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
) -> bool {
    let observable = |cell_pointer: &Address| cell_pointer.base.observable_by_load(&pointer.base);
    let runs_match = left.cells.observable_runs_match(&right.cells, |run| {
        candidates.admits_block(&run.base().base) && observable(run.base())
    });
    let answer = match runs_match {
        Some(false) => false,
        Some(true) => observable_entries_match(
            candidates,
            left.cells.concrete(),
            right.cells.concrete(),
            observable,
        ),
        None => {
            // The runs do not pair up: walk both stores' candidate cells in
            // order, as the logical maps would, spelling a run's slots only
            // as the walk reaches them, so a difference early in the walk
            // stops it there.
            let visited = std::cell::Cell::new(0usize);
            let equal = left
                .cells
                .candidate_logical_entries(candidates)
                .inspect(|_| visited.set(visited.get() + 1))
                .filter(|(key, _)| observable(key))
                .eq(right
                    .cells
                    .candidate_logical_entries(candidates)
                    .inspect(|_| visited.set(visited.get() + 1))
                    .filter(|(key, _)| observable(key)));
            crate::instrumentation::record_deterministic_work(visited.get());
            equal
        }
    };
    #[cfg(debug_assertions)]
    if left
        .cells
        .runs()
        .chain(right.cells.runs())
        .all(|run| run.count() <= crate::kernel::primitives::CHECKED_RUN_SLOTS)
    {
        crate::instrumentation::uncharged_debug_check(|| {
            assert_eq!(
                answer,
                observable_entries_match(
                    candidates,
                    left.cells.logical(),
                    right.cells.logical(),
                    observable,
                ),
                "comparing two memories' runs whole disagrees with comparing their cells for a load at {pointer:?}"
            );
        });
    }
    answer
}

/// Whether the candidate entries `observable` accepts are the same in both
/// maps. Charges one work unit per candidate entry visited.
fn observable_entries_match<K: BlockKeyed, V: PartialEq>(
    candidates: &AliasCandidates,
    left: &HashedOrdMap<K, V>,
    right: &HashedOrdMap<K, V>,
    observable: impl Fn(&K) -> bool,
) -> bool {
    if left.ptr_eq(right) {
        return true;
    }
    let visited = std::cell::Cell::new(0usize);
    let equal = candidates
        .entries(left)
        .inspect(|_| visited.set(visited.get() + 1))
        .filter(|(key, _)| observable(key))
        .eq(candidates
            .entries(right)
            .inspect(|_| visited.set(visited.get() + 1))
            .filter(|(key, _)| observable(key)));
    crate::instrumentation::record_deterministic_work(visited.get());
    equal
}

/// [`observable_entries_match`] for a set.
fn observable_elements_match<K: BlockKeyed>(
    candidates: &AliasCandidates,
    left: &HashedOrdSet<K>,
    right: &HashedOrdSet<K>,
    observable: impl Fn(&K) -> bool,
) -> bool {
    let visited = std::cell::Cell::new(0usize);
    let equal = candidates
        .elements(left)
        .inspect(|_| visited.set(visited.get() + 1))
        .filter(|key| observable(key))
        .eq(candidates
            .elements(right)
            .inspect(|_| visited.set(visited.get() + 1))
            .filter(|key| observable(key)));
    crate::instrumentation::record_deterministic_work(visited.get());
    equal
}

/// Whether the two states agree about every object this load may name.
///
/// Havoc markers are global state identities and therefore remain even
/// though their synthetic concrete block names are distinct from ordinary
/// pointers. Every other block is selected with the same may-alias predicate
/// as cells. A never-address-taken local is the one safe omission: no pointer
/// value in the program can designate it.
fn observable_blocks_match_for_load(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
    candidates: &AliasCandidates,
) -> bool {
    // The havoc markers by their name ranges, then the candidate blocks the
    // load may name. A marker that is also a candidate is compared twice,
    // on both sides alike.
    havoc_marker_blocks(&left.blocks).eq(havoc_marker_blocks(&right.blocks))
        && observable_entries_match(candidates, &left.blocks, &right.blocks, |block| {
            !local_block_no_pointer_can_reach(block) && block.observable_by_load(&pointer.base)
        })
}

/// Whether heap facts that can change this load agree in two unrelated
/// states.
///
/// Heap metadata is part of load evaluation even when no concrete cell is
/// cached: the load reads deallocation, uninitialized-cell, retained
/// initialization and calloc-zero facts directly. Pending allocation and
/// reallocation bookkeeping is deliberately absent; it changes future path
/// refinement, not what an existing load reads. A fresh heap block is
/// structurally distinct from every other block, so filter each map by the
/// same observable-block question instead of requiring unrelated heap
/// allocations to match.
fn observable_heap_metadata_matches_for_load(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
    candidates: &AliasCandidates,
) -> bool {
    let observable = |candidate: &Address| candidate.base.observable_by_load(&pointer.base);
    observable_entries_match(
        candidates,
        &left.heap.deallocated_allocations,
        &right.heap.deallocated_allocations,
        observable,
    ) && observable_elements_match(
        candidates,
        &left.heap.uninitialized_allocations,
        &right.heap.uninitialized_allocations,
        observable,
    ) && observable_entries_match(
        candidates,
        &left.heap.uninitialized_objects,
        &right.heap.uninitialized_objects,
        |candidate| candidate.base.observable_by_load(&pointer.base),
    ) && observable_entries_match(
        candidates,
        left.heap.initialized.as_map(),
        right.heap.initialized.as_map(),
        observable,
    ) && observable_entries_match(
        candidates,
        left.heap.initialized.partial_map(),
        right.heap.initialized.partial_map(),
        observable,
    ) && observable_elements_match(
        candidates,
        &left.heap.zeroed_allocations,
        &right.heap.zeroed_allocations,
        observable,
    ) && observable_entries_match(
        candidates,
        &left.heap.zeroed_prefix_allocations,
        &right.heap.zeroed_prefix_allocations,
        observable,
    )
}

#[cfg(test)]
#[test]
fn unrelated_forgotten_states_do_not_prove_their_loads_equal() {
    let pointer = Address::new("unrelated-forgotten".into(), AddressOffset::constant(0));
    let shell = SymbolicMemory::new().with_block("unrelated-forgotten", 4);
    let left_source = crate::kernel::intern_memory_ref(&shell.clone().store(
        pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(1),
    ));
    let right_source = crate::kernel::intern_memory_ref(&shell.clone().store(
        pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(2),
    ));
    let mut left = shell.clone();
    left.mark_forgotten_from(&left_source);
    let mut right = shell;
    right.mark_forgotten_from(&right_source);

    assert_eq!(
        left.cells, right.cells,
        "the attack has identical cell maps"
    );
    assert_ne!(
        left.forgotten.forgotten_from, right.forgotten.forgotten_from,
        "the maps describe different underlying states"
    );
    assert!(
        !memories_match_for_pointer_load(&left, &right, &pointer),
        "a cell-map match must not erase the identity of forgotten knowledge"
    );

    use crate::kernel::test_terms::{read_word, view};
    let load = |memory: &SymbolicMemory| {
        read_word(
            ProgramPoint::unplaced(&(crate::kernel::intern_memory_ref(memory))),
            pointer.clone(),
            crate::kernel::LoadKind::Int32,
        )
    };
    assert!(
        !PureFactContext::new()
            .memory_load_operands_proven_equal(view(&load(&left)), view(&load(&right))),
        "unconnected states over different forgotten sources are not one load"
    );
}

#[cfg(test)]
#[test]
fn unrelated_states_do_not_erase_object_or_heap_state_visible_to_the_load() {
    let loads_proven_equal = |left: &SymbolicMemory, right: &SymbolicMemory, pointer: &Address| {
        use crate::kernel::test_terms::{read_word, view};
        let load = |memory: &SymbolicMemory| {
            read_word(
                ProgramPoint::unplaced(&(crate::kernel::intern_memory_ref(memory))),
                pointer.clone(),
                crate::kernel::LoadKind::Int32,
            )
        };
        PureFactContext::new()
            .memory_load_operands_proven_equal(view(&load(left)), view(&load(right)))
    };
    let symbolic = Address::new(
        AddressBase::Symbolic(Variable(7_620_001)),
        AddressOffset::constant(0),
    );
    let bare = SymbolicMemory::new();
    let with_global = bare
        .clone()
        .with_block_without_derivation("global:unrelated-retained_state", 4);
    assert!(
        !memories_match_for_pointer_load(&bare, &with_global, &symbolic),
        "a symbolic load can designate the object present on only one side"
    );
    assert!(
        !loads_proven_equal(&bare, &with_global, &symbolic),
        "object disagreement in unrelated states cannot prove load equality"
    );

    let heap_pointer = Address::new(AddressBase::Heap(7_620_002), AddressOffset::constant(0));
    let heap_shell =
        SymbolicMemory::new().with_block_without_derivation(heap_pointer.base.clone(), 4);
    let mut uninitialized = heap_shell.clone();
    std::sync::Arc::make_mut(&mut uninitialized.heap)
        .live_allocations
        .insert(heap_pointer.clone(), AllocationSize::int32(4));
    std::sync::Arc::make_mut(&mut uninitialized.heap)
        .uninitialized_allocations
        .insert(heap_pointer.clone());
    let mut zeroed = heap_shell;
    std::sync::Arc::make_mut(&mut zeroed.heap)
        .live_allocations
        .insert(heap_pointer.clone(), AllocationSize::int32(4));
    std::sync::Arc::make_mut(&mut zeroed.heap)
        .zeroed_allocations
        .insert(heap_pointer.clone());
    assert!(
        !memories_match_for_pointer_load(&uninitialized, &zeroed, &heap_pointer),
        "an uninitialized load and calloc's implicit zero are not one value"
    );
    assert!(
        !loads_proven_equal(&uninitialized, &zeroed, &heap_pointer),
        "heap-read metadata disagreement cannot prove load equality"
    );

    let concrete = Address::new("unrelated-concrete".into(), AddressOffset::constant(0));
    let concrete_memory = SymbolicMemory::new().with_block("unrelated-concrete", 4);
    let mut with_unrelated_heap = concrete_memory.clone();
    std::sync::Arc::make_mut(&mut with_unrelated_heap.blocks)
        .insert(AddressBase::Heap(7_620_003), MemoryBlock::new(4));
    std::sync::Arc::make_mut(&mut with_unrelated_heap.heap)
        .live_allocations
        .insert(
            Address::new(AddressBase::Heap(7_620_003), AddressOffset::constant(0)),
            AllocationSize::int32(4),
        );
    assert!(
        memories_match_for_pointer_load(&concrete_memory, &with_unrelated_heap, &concrete),
        "a fresh allocation cannot affect a load through another concrete block"
    );
    assert!(
        !loads_proven_equal(&concrete_memory, &with_unrelated_heap, &concrete),
        "unrelated states need explicit preservation evidence"
    );
    let (_, _, equality) = crate::kernel::tests::explicit_frame(
        &concrete_memory,
        &with_unrelated_heap,
        &concrete,
        ProgramType::Int32,
        &PureFactContext::new(),
    )
    .expect("the allocation footprint is separate from this concrete block");
    assert!(
        PureFactContext::new()
            .assume_proposition(equality.clone())
            .contains_known(&equality)
    );

    let pending_base = Address::new(
        AddressBase::Symbolic(Variable(7_620_004)),
        AddressOffset::constant(0),
    );
    let with_pending = concrete_memory.clone().with_pending_heap_allocation(
        pending_base,
        AllocationSize::int32(4),
        false,
    );
    assert!(
        memories_match_for_pointer_load(&concrete_memory, &with_pending, &concrete),
        "an unresolved future allocation changes no existing load"
    );
}

/// Returns a canonical representation of the portion of memory observable by
/// one atomic load. Only a block proven distinct from the load's block cannot
/// affect it; a block that is merely named differently, such as a `global:`
/// block beside an `ExternalArgument` pointer, stays. A block made only
/// of cached loads from one common source is observationally that source, so
/// collapse it before discarding unrelated blocks. Loop and call havoc markers
/// are global state identities, so they remain observable at every
/// non-local pointer until an explicit effect fact frames that pointer.
pub(in crate::kernel) fn canonical_memory_for_pointer_load(
    memory: &SymbolicMemory,
    pointer: &Address,
) -> SymbolicMemory {
    // Canonicalization is assumption-free and deterministic, so memoize by
    // interned state identity; the intern also dedups the key storage.
    let key = (super::intern_memory_ref(memory), pointer.clone());
    if let Some(hit) = CANONICAL_MEMORY_CACHE.with(|cache| cache.borrow().get(&key).cloned()) {
        return hit;
    }
    let result = crate::instrumentation::measure_operation(
        "kernel",
        "canonical form",
        "canonical memory for load: miss",
        || canonical_memory_for_pointer_load_uncached(memory, pointer),
    );
    CANONICAL_MEMORY_CACHE.with(|cache| cache.borrow_mut().insert(key, result.clone()));
    result
}

/// The elements that answer for every live slot of `run` in a per-slot
/// question about how its slots' loads are named, or `None` when each slot
/// has to be asked itself.
///
/// A slot's value is the canonical load of its own element in the run's
/// source. When that source holds nothing a load of the run's block could
/// observe — no cell, no typed view and no live run slot in any block such a
/// load may alias — every element's load projects the source to the same
/// memory: the projection depends on the pointer only through the cells and
/// views it keeps, of which there are none, and through the pointer's block,
/// which every element shares. A projection with no recorded derivation is
/// then the point every element's load is named at. What is left to differ
/// between two elements is the pointer's spelling: element 0 is spelled as
/// the base itself, the element whose shift cancels a constant the base ends
/// in (if any) as the base's bare stem, and every other element as that stem
/// plus its own constant ([`CellRun::slot_pointer`]), so the first live
/// element of each of those shapes answers for its shape.
///
/// [`CellRun::slot_pointer`]: crate::kernel::primitives::CellRun::slot_pointer
pub(in crate::kernel) fn run_shape_representatives(
    run: &crate::kernel::primitives::CellRun,
) -> Option<Vec<u32>> {
    if let crate::kernel::primitives::RunValueMode::Copy { source_base } = run.value_mode() {
        let source_run = crate::kernel::primitives::CellRun::new_at(
            source_base.clone(),
            run.element_width(),
            run.element_type(),
            run.count(),
            run.reading_source().clone(),
            crate::kernel::primitives::RunValueMode::Load,
            run.holes().clone(),
        );
        if copied_source_has_observable_slots(&source_run) {
            return None;
        }
        let source_stem = run_stem_slot(&source_run);
        let destination_stem = run_stem_slot(run);
        let mut representatives = Vec::new();
        for index in [Some(0), source_stem, destination_stem]
            .into_iter()
            .flatten()
        {
            if index < run.count()
                && !run.holes().contains(index)
                && !representatives.contains(&index)
            {
                representatives.push(index);
            }
        }
        if let Some(index) = run.live_indexes().find(|index| {
            *index != 0 && Some(*index) != source_stem && Some(*index) != destination_stem
        }) {
            representatives.push(index);
        }
        if let Some(first) = run.live_indexes().next()
            && !representatives.contains(&first)
        {
            representatives.push(first);
        }
        for index in &representatives {
            let pointer = source_run.slot_pointer(*index);
            let value = source_run.value(*index);
            if materialized_cell_source(&pointer, &value)
                .is_some_and(|source| source.derivation().is_some())
            {
                return None;
            }
        }
        return Some(representatives);
    }
    let first = run.live_indexes().next()?;
    // A constant run reads nothing, so no source cell can be observed.
    if run
        .source()
        .is_some_and(|source| source_holds_cells_observable_by(&source, &run.base().base))
    {
        return None;
    }
    let stem = run_stem_slot(run).filter(|index| !run.holes().contains(*index));
    let first_later = run
        .live_indexes()
        .find(|later| *later > 0 && Some(*later) != stem);
    let mut representatives = vec![first];
    for representative in first_later.into_iter().chain(stem) {
        if !representatives.contains(&representative) {
            representatives.push(representative);
        }
    }
    for representative in &representatives {
        let cell_pointer = run.slot_pointer(*representative);
        let value = run.value(*representative);
        if materialized_cell_source(&cell_pointer, &value)
            .is_some_and(|named_at| named_at.derivation().is_some())
        {
            return None;
        }
    }
    Some(representatives)
}

// A copied run can skip represented source lanes: those were captured as
// independent cells/runs and are holes here. Only a live slot that could fold
// to a stored value invalidates the uniform spelling argument. Walk source
// representations, never the logical array length.
fn copied_source_has_observable_slots(run: &crate::kernel::primitives::CellRun) -> bool {
    let source = run.reading_source().seen_memory();
    if !source_holds_cells_observable_by(&source, &run.base().base) {
        return false;
    }
    let source = source.memory();
    let candidates = AliasCandidates::of_block(&run.base().base);
    let width = i64::from(run.element_width());
    let intersects = |shift: i64, bytes: u64| {
        let low = shift.div_euclid(width).max(0).min(i64::from(run.count())) as u32;
        let Some(end) = shift.checked_add(i64::try_from(bytes).unwrap_or(i64::MAX)) else {
            return true;
        };
        let high = (end.saturating_add(width - 1).div_euclid(width))
            .max(0)
            .min(i64::from(run.count())) as u32;
        !run.holes().covers_range(low, high)
    };
    for (pointer, value) in candidates.entries(source.cells.concrete()) {
        crate::instrumentation::record_deterministic_work(1);
        if !pointer.base.observable_by_load(&run.base().base) {
            continue;
        }
        let RunAccess::Shift(shift) = run_access(run, pointer) else {
            return true;
        };
        if intersects(shift, u64::from(value.byte_width())) {
            return true;
        }
    }
    if candidates.any_entry(&source.union_cells, |(pointer, _), _| {
        pointer.base.observable_by_load(&run.base().base)
    }) {
        return true;
    }
    for held in source.cells.candidate_runs(&candidates) {
        crate::instrumentation::record_deterministic_work(1);
        if !held.base().base.observable_by_load(&run.base().base) {
            continue;
        }
        let RunAccess::Shift(shift) = run_access(run, held.base()) else {
            return true;
        };
        for (low, high) in held.live_intervals().intervals() {
            if intersects(
                shift.saturating_add(i64::from(low) * i64::from(held.element_width())),
                u64::from(high - low) * u64::from(held.element_width()),
            ) {
                return true;
            }
        }
    }
    false
}

/// The later element of `run` spelled as its base's bare stem: the one whose
/// shift cancels a negative constant the base ends in.
fn run_stem_slot(run: &crate::kernel::primitives::CellRun) -> Option<u32> {
    let (stem, constant) = crate::kernel::primitives::offset_stem_and_constant(&run.base().offset);
    stem?;
    let width = i64::from(run.element_width());
    if constant >= 0 || width <= 0 || constant % width != 0 {
        return None;
    }
    u32::try_from(-constant / width)
        .ok()
        .filter(|index| *index < run.count())
}

/// Whether `source` holds a cell, a typed view or a live run slot that a
/// load in `block` could observe. A function of the state and the block
/// alone, asked of a run's source by every walk that visits the run, so it
/// is memoized by interned state identity; a miss visits the source's
/// candidate entries up to the first observable one.
fn source_holds_cells_observable_by(
    source: &crate::kernel::primitives::SharedMemory,
    block: &crate::kernel::primitives::AddressBase,
) -> bool {
    let key = (source.clone(), block.clone());
    if let Some(known) = SOURCE_OBSERVABLE_BY_BLOCK.with(|memo| memo.borrow().get(&key).copied()) {
        return known;
    }
    let memory = source.memory();
    let candidates = AliasCandidates::of_block(block);
    // An unresolved block's candidates are every block, slots no pointer
    // value reaches included; the store's maintained reachable map leaves
    // those out, so the first observable cell is found without visiting
    // every such slot ahead of it.
    let observable_cell = if matches!(
        block,
        crate::kernel::primitives::AddressBase::Symbolic(_)
            | crate::kernel::primitives::AddressBase::Load(_)
            | crate::kernel::primitives::AddressBase::SliceData(_)
    ) {
        let mut visited = 0usize;
        let found = memory
            .cells
            .caught_up_pointer_reachable()
            .iter()
            .inspect(|_| visited += 1)
            .any(|(cell, _)| cell.base.observable_by_load(block));
        crate::instrumentation::record_deterministic_work(visited);
        found
    } else {
        candidates.any_entry(memory.cells.concrete(), |cell, _| {
            cell.base.observable_by_load(block)
        })
    };
    let observable = observable_cell
        || candidates.any_entry(&memory.union_cells, |(cell, _), _| {
            cell.base.observable_by_load(block)
        })
        || memory
            .cells
            .candidate_runs(&candidates)
            .any(|other| other.base().base.observable_by_load(block));
    SOURCE_OBSERVABLE_BY_BLOCK.with(|memo| {
        let mut memo = memo.borrow_mut();
        if memo.len() >= RESOLUTION_QUERY_MEMO_LIMIT {
            memo.clear();
        }
        memo.insert(key, observable);
    });
    observable
}

/// The representative of element `index` among `representatives`
/// ([`run_shape_representatives`]): element 0 and the bare-stem element
/// answer for themselves, and the first other later representative for
/// every other later element.
#[cfg(debug_assertions)]
pub(in crate::kernel) fn run_shape_representative(
    run: &crate::kernel::primitives::CellRun,
    representatives: &[u32],
    index: u32,
) -> u32 {
    let stem = run_stem_slot(run);
    if index == 0 || Some(index) == stem {
        return index;
    }
    *representatives
        .iter()
        .find(|representative| **representative > 0 && Some(**representative) != stem)
        .unwrap_or(&representatives[0])
}

/// The load-canonical source of each live slot of `run`, as
/// [`canonical_memory_for_pointer_load_uncached`] asks it of a cell: one
/// answer per spelling shape where [`run_shape_representatives`] finds the
/// slots uniform, and one per slot otherwise.
fn run_materialization_sources(
    run: &crate::kernel::primitives::CellRun,
) -> Vec<Option<SymbolicMemory>> {
    let slot_source = |index: u32| {
        let cell_pointer = run.slot_pointer(index);
        let value = run.value(index);
        let source = materialized_cell_source(&cell_pointer, &value)?;
        Some(canonical_memory_for_pointer_load(&source, &cell_pointer))
    };
    let Some(representatives) = run_shape_representatives(run) else {
        return run.live_indexes().map(slot_source).collect();
    };
    let answers = representatives
        .iter()
        .map(|index| slot_source(*index))
        .collect::<Vec<_>>();
    #[cfg(debug_assertions)]
    if run.count() <= crate::kernel::primitives::CHECKED_RUN_SLOTS {
        crate::instrumentation::uncharged_debug_check(|| {
            for index in run.live_indexes() {
                let representative = run_shape_representative(run, &representatives, index);
                let position = representatives
                    .iter()
                    .position(|candidate| *candidate == representative)
                    .expect("a listed representative");
                assert_eq!(
                    slot_source(index),
                    answers[position],
                    "a run's load-canonical source for its spelling shape disagrees with element {index}'s own in {run:?}"
                );
            }
        });
    }
    answers
}

fn canonical_memory_for_pointer_load_uncached(
    memory: &SymbolicMemory,
    pointer: &Address,
) -> SymbolicMemory {
    // A state met again while its own canonical form is being computed
    // is a cycle through the materialized cells and stands for itself.
    let Some(_query) = ResolutionQueryGuard::enter(ResolutionQuery::CanonicalMemory(
        super::intern_memory_ref(memory),
        pointer.clone(),
    )) else {
        return memory.clone();
    };
    // A cell in a block proven distinct from the load's is not observable
    // by it, so every scan below visits the candidates alone.
    let candidates = AliasCandidates::of_block(&pointer.base);
    let unresolved = matches!(
        pointer.base,
        AddressBase::Symbolic(_)
            | AddressBase::Load(_)
            | AddressBase::SliceData(_)
            | AddressBase::ExternalArgument
            | AddressBase::ExternalObject(_)
    );
    // A load through an unresolved pointer observes only pointer-reachable
    // cells; reading them from the store's maintained reachable map skips
    // the slots no pointer value can reach without visiting each one.
    let reachable = unresolved.then(|| {
        if matches!(
            pointer.base,
            AddressBase::ExternalArgument | AddressBase::ExternalObject(_)
        ) {
            memory.cells.caught_up_external_reachable()
        } else {
            memory.cells.caught_up_pointer_reachable()
        }
    });
    let mut visited = 0usize;
    // Lazily: the collection below stops at the first cell that is not a
    // cached load, so an ordinary store costs one visit, not every cell.
    let observable: Box<dyn Iterator<Item = (&Address, &crate::kernel::StoredMemoryValue)>> =
        match &reachable {
            Some(reachable) => Box::new(reachable.iter()),
            None => Box::new(candidates.entries(memory.cells.concrete())),
        };
    let materialization_sources = observable
        .inspect(|_| visited += 1)
        .filter(|(cell_pointer, _)| cell_pointer.base.observable_by_load(&pointer.base))
        .map(|(cell_pointer, value)| {
            let source = retained_cell_source(cell_pointer, value)?;
            Some(canonical_memory_for_pointer_load(&source, cell_pointer))
        })
        .chain(
            memory
                .cells
                .candidate_runs(&candidates)
                .filter(|run| run.base().base.observable_by_load(&pointer.base))
                .flat_map(run_materialization_sources),
        )
        .collect::<Option<Vec<_>>>();
    crate::instrumentation::record_deterministic_work(visited);
    let common_materialization_source = materialization_sources.as_ref().and_then(|sources| {
        let first = sources.first()?;
        sources
            .iter()
            .all(|source| source == first)
            .then(|| first.clone())
    });
    let jumped = common_materialization_source.is_some();
    let mut canonical = common_materialization_source.unwrap_or_else(|| memory.clone());
    if jumped {
        // The jump rebases the load onto the cells' common source, which
        // witnesses only that the surviving cells are unchanged since that
        // source. The original memory's havoc markers must survive the
        // jump: a havoc may have written the loaded pointer itself, and
        // erasing the marker would let the canonical-equality shortcut
        // treat the load as unchanged with no frame evidence (pinned by
        // `sibling_materialization_cells_must_not_launder_a_havoc`).
        let markers = havoc_marker_blocks(&memory.blocks)
            .map(|(block, size)| (block.clone(), size.clone()))
            .collect::<Vec<_>>();
        let blocks = std::sync::Arc::make_mut(&mut canonical.blocks);
        for (block, size) in markers {
            blocks.get_or_insert(block, size);
        }
        // A forget mark survives the jump for the same reason a havoc marker
        // does, and it is the source's mark that must not be inherited: the
        // cells' common source may be a state this one has since forgotten
        // things from, and wearing that state's identity is exactly what
        // names a changed load `old(...)`.
        std::sync::Arc::make_mut(&mut canonical.forgotten).forgotten_from =
            memory.forgotten.forgotten_from;
        std::sync::Arc::make_mut(&mut canonical.forgotten).join_inputs =
            memory.forgotten.join_inputs.clone();
    }
    // Only the cells below decide what a load reads. Declaring a block writes
    // nothing, so the block list stays the load's own block plus the havoc
    // markers even where a cell of another block is kept.
    //
    // Each map is rebuilt from the entries it keeps, found by key range, so
    // the unrelated blocks and cells are never visited.
    let blocks = canonical
        .blocks
        .get(&pointer.base)
        .map(|size| (pointer.base.clone(), size.clone()))
        .into_iter()
        .chain(
            havoc_marker_blocks(&canonical.blocks)
                .map(|(block, size)| (block.clone(), size.clone())),
        )
        .collect::<super::super::primitives::MemoryBlocks>();
    //
    // A jump keeps only the source cells this memory still holds: the
    // surviving cells are materializations of the source, but a source cell
    // this memory lacks was erased since (a havoc wrote it), and carrying it
    // over would make the state the load names record a value the cell no
    // longer holds (pinned by
    // `a_load_projection_jump_does_not_restore_a_havocked_cell`).
    let mut cells = (*canonical.cells).clone();
    let keep = |cell_pointer: &Address, _, width| {
        cell_pointer.base.observable_by_load(&pointer.base)
            && !cell_disjoint_from_load_by_constant_offset(cell_pointer, width, pointer)
            && (!jumped || memory.cells.contains_key(cell_pointer))
    };
    // A load through an unresolved pointer observes every pointer-reachable
    // cell outside a few key ranges; projecting from the store's maintained
    // reachable map keeps the cells of other objects without visiting them,
    // so the cost does not grow with every object the memory holds.
    let mut visited = match unresolved
        .then(|| cells.retain_for_unresolved_load(pointer, keep))
        .flatten()
    {
        Some(visited) => visited,
        None => cells.retain_only_candidates_by(&candidates, keep, |run| {
            // Dropping a run this memory does not hold forgets knowledge,
            // which a projection may always do.
            if jumped && !memory.cells.holds_run(run) {
                return (SlotSet::Nothing, RuleAnswer::Sound);
            }
            run_slots_kept_by_load_projection(run, pointer)
        }),
    };
    let union_cells = candidates
        .entries(&canonical.union_cells)
        .inspect(|_| visited += 1)
        .filter(|((cell_pointer, _), value)| {
            cell_pointer.base.observable_by_load(&pointer.base)
                && !cell_disjoint_from_load_by_constant_offset(
                    cell_pointer,
                    value.physical_cell_width(),
                    pointer,
                )
        })
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect::<HashedOrdMap<_, _>>();
    crate::instrumentation::record_deterministic_work(visited);
    canonical.blocks = std::sync::Arc::new(blocks);
    canonical.cells = std::sync::Arc::new(cells);
    canonical.union_cells = std::sync::Arc::new(union_cells);
    // A read is named by its version point and cell. A retired local is part
    // of what this load observes only when the load may alias it and some
    // pointer value can reach it (`retirements_agree_for_load` compares the
    // same entries); the others are lifetime bookkeeping, not this read's
    // bytes, and must not give one version two names. The candidates are the
    // maintained addressable subset, so this visits no unreachable local.
    let forgotten = std::sync::Arc::make_mut(&mut canonical.forgotten);
    let mut ended = forgotten.ended_addressable_local_blocks.clone();
    ended.retain(|block| block.observable_by_load(&pointer.base));
    forgotten.ended_local_blocks = ended.clone();
    forgotten.ended_addressable_local_blocks = ended;
    // Which blocks a call may have freed or taken is no part of this read's bytes.
    forgotten.retired_heap_blocks = Default::default();
    forgotten.taken_static_blocks = Default::default();
    canonical.record_diagnostic_transform(
        "project memory for pointer read",
        vec![memory.clone()],
        vec![ProgramValue::pointer(pointer.clone())],
    );
    canonical
}

/// The loop- and call-havoc marker blocks of a block map, found as the two
/// key ranges their name prefixes occupy (concrete block names order as
/// strings, so the names sharing a prefix are contiguous).
pub(in crate::kernel) fn havoc_marker_blocks(
    blocks: &HashedOrdMap<AddressBase, MemoryBlock>,
) -> impl Iterator<Item = (&AddressBase, &MemoryBlock)> {
    ["call-havoc:", "havoc:"]
        .into_iter()
        .flat_map(move |prefix| {
            blocks
                .range::<_, AddressBase>(AddressBase::Concrete(prefix.to_string())..)
                .take_while(move |(block, _)| block.starts_with(prefix))
        })
}

/// Splits a pointer offset into its non-constant atoms and total constant
/// byte shift.
///
/// The offset is an exact sum, so its summands are what may be separated:
/// every `Constant` summand joins the shift, and so does an `int32` scaled
/// index whose value is a constant, at its signed value times the width.
/// A scaled index that is not a constant is one atom, *whole*. Its value is
/// a 32-bit word, and `Int32Scaled { i + c }` is `sext(i + c) * w`, which is
/// `sext(i) * w + c * w` only when `i + c` does not wrap. A signed C index
/// cannot wrap there, but an index converted from an unsigned sum
/// (`(int32)(u + 2147483648u)`) wraps by definition, and reading its
/// constant into the shift placed the access `2^32` elements from where it
/// is: a store the facts kept inside a run was judged to miss every slot.
/// This split has no facts to prove the sum does not wrap, so it never
/// takes the sum apart; pairs such as `i` and `i + 1` are decided by the
/// fact-reading ladders instead, which compare the words themselves.
///
/// A constant that would take the shift out of `i64` is an atom too, so the
/// parts always sum to the exact offset.
pub(in crate::kernel) fn offset_atoms_and_constant(
    offset: &AddressOffset,
) -> (Vec<AddressOffset>, i64) {
    fn collect(offset: &AddressOffset, atoms: &mut Vec<AddressOffset>, shift: &mut i64) {
        match offset.view() {
            OffsetView::Constant(value) => match shift.checked_add(value) {
                Some(sum) => *shift = sum,
                None => atoms.push(offset.clone()),
            },
            OffsetView::Add(left, right) => {
                collect(left, atoms, shift);
                collect(right, atoms, shift);
            }
            OffsetView::Int32Scaled { index, byte_width } => {
                match index
                    .operand_view()
                    .word32_constant()
                    .map(|value| i64::from(value as i32))
                    .and_then(|value| value.checked_mul(byte_width))
                    .and_then(|bytes| shift.checked_add(bytes))
                {
                    Some(sum) => *shift = sum,
                    None => atoms.push(offset.clone()),
                }
            }
            OffsetView::Variable(_) | OffsetView::Int64Scaled { .. } => atoms.push(offset.clone()),
        }
    }
    let mut atoms = Vec::new();
    let mut shift = 0;
    collect(offset, &mut atoms, &mut shift);
    atoms.sort();
    (atoms, shift)
}

/// Where an access lies relative to the elements of a [`CellRun`], decided for
/// the whole run: the element slots all share the run base's non-constant
/// atoms and differ only in their constant byte shift, so every per-cell rule
/// below that compares an access with a slot by its atoms and constant shift
/// answers the same way for a whole interval of elements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::kernel) enum RunAccess {
    /// The access is in a block proven distinct from the run's.
    DistinctBlock,
    /// The access has the run base's atoms and this constant byte shift from
    /// element 0.
    Shift(i64),
    /// The access has the run base's atoms plus one scaled index, and this
    /// constant byte shift from element 0.
    Scaled {
        index: crate::kernel::SharedMachineIntegerTerm,
        scale: i64,
        shift: i64,
    },
    /// The same with an unsigned 64-bit index, which is not read as a
    /// signed word.
    ScaledWide {
        index: crate::kernel::SharedMachineIntegerTerm,
        scale: i64,
        shift: i64,
    },
    /// Anything else: another base, a block that may be the run's, or a
    /// shape with more than one extra atom.
    Other,
}

/// [`RunAccess`] for `pointer`, read structurally.
pub(in crate::kernel) fn run_access(run: &CellRun, pointer: &Address) -> RunAccess {
    if run.base().blocks_proven_distinct(pointer) {
        return RunAccess::DistinctBlock;
    }
    if run.base().base != pointer.base {
        return RunAccess::Other;
    }
    let (base_atoms, base_shift) = offset_atoms_and_constant(&run.base().offset);
    let (atoms, shift) = offset_atoms_and_constant(&pointer.offset);
    let Some(shift) = shift.checked_sub(base_shift) else {
        return RunAccess::Other;
    };
    if atoms == base_atoms {
        return RunAccess::Shift(shift);
    }
    // One extra atom beyond the base's: remove the base's atoms one by one.
    let mut rest = atoms;
    for atom in &base_atoms {
        let Some(position) = rest.iter().position(|candidate| candidate == atom) else {
            return RunAccess::Other;
        };
        rest.remove(position);
    }
    let [atom] = rest.as_slice() else {
        return RunAccess::Other;
    };
    match atom.view() {
        OffsetView::Int32Scaled { index, byte_width } if byte_width > 0 => RunAccess::Scaled {
            index,
            scale: byte_width,
            shift,
        },
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned: true,
        } if byte_width > 0 => RunAccess::ScaledWide {
            index,
            scale: byte_width,
            shift,
        },
        _ => RunAccess::Other,
    }
}

/// [`PureFactContext::resolve_memory_load_value`]'s cell scan over one run:
/// the live slot whose pointer a load at `pointer` is at, and whether some
/// other live slot is neither proven at it nor proven elsewhere. `None`
/// sends the caller to assumption-aware compact slot selection.
///
/// That scan compares start addresses. A pointer in a block proven distinct
/// from the run's is elsewhere than every slot. One with the base's atoms and
/// a constant shift is at the slot starting at that shift, if there is one,
/// and at a different constant distance from every other slot, which the
/// facts need not be consulted to tell apart.
///
/// [`PureFactContext::resolve_memory_load_value`]: crate::kernel::PureFactContext::resolve_memory_load_value
pub(in crate::kernel) fn run_slots_resolving_load(
    run: &CellRun,
    pointer: &Address,
) -> Option<(Option<u32>, bool)> {
    // One step of the caller's scan, which charges the visit.
    match run_access(run, pointer) {
        RunAccess::DistinctBlock => Some((None, false)),
        RunAccess::Shift(shift) => {
            let width = i64::from(run.element_width());
            let index = (width > 0 && shift >= 0 && shift % width == 0)
                .then(|| u32::try_from(shift / width).ok())
                .flatten()
                .filter(|index| *index < run.count() && !run.holes().contains(*index));
            Some((index, false))
        }
        RunAccess::Scaled { .. } | RunAccess::ScaledWide { .. } | RunAccess::Other => None,
    }
}

/// The elements of `run` whose bytes `[k * width, k * width + value_width)`
/// meet the access bytes `[shift, shift + bytes)`, as `low..high`.
pub(in crate::kernel) fn run_elements_meeting(run: &CellRun, shift: i64, bytes: i64) -> (u32, u32) {
    let width = i64::from(run.element_width()).max(1);
    let value_width = i64::from(run.value_width()).max(1);
    // k * width < shift + bytes  and  shift < k * width + value_width
    let high = (shift + bytes - 1).div_euclid(width) + 1;
    let low = (shift - value_width).div_euclid(width) + 1;
    let clamp = |value: i64| value.clamp(0, i64::from(run.count())) as u32;
    let (low, high) = (clamp(low), clamp(high));
    (low, high.max(low))
}

/// Which of `run`'s live slots the distinct-cell reduction of a load of
/// `bytes` bytes at `pointer` keeps: every slot not both proven distinct from
/// the load and proven to share none of its bytes.
///
/// `normalized` holds the pointer with its exactly known index constants
/// substituted, computed on the first run a query asks about and shared by
/// the rest.
pub(in crate::kernel) fn run_slots_kept_by_load_reduction(
    run: &CellRun,
    pointer: &Address,
    normalized: &std::cell::OnceCell<Address>,
    bytes: u32,
    assumptions: &PureFactContext,
) -> (SlotSet, RuleAnswer) {
    let normalized =
        normalized.get_or_init(|| pointer_with_exact_index_constants(pointer, assumptions));
    (
        run_slots_kept_by_load_reduction_set(run, normalized, bytes),
        RuleAnswer::Sound,
    )
}

/// The slots of [`run_slots_kept_by_load_reduction`]. Dropping a cell only
/// renames the load at a state that does not record it, so the answer
/// has two obligations, not one: it may drop a slot only when the slot's
/// bytes provably miss the load's, which the constant byte arithmetic of a
/// `Shift` decides for every slot at once, and it may keep any slot, which is
/// what it does for a symbolic index (the ladder may still drop an element a
/// fact bounds away; keeping it names the load at a state that records
/// one more cell, which the load does not read).
fn run_slots_kept_by_load_reduction_set(
    run: &CellRun,
    normalized: &Address,
    bytes: u32,
) -> SlotSet {
    match run_access(run, normalized) {
        RunAccess::DistinctBlock => SlotSet::Nothing,
        // Common atoms and unequal constants are distinct addresses, and the
        // constant gap decides the bytes exactly: a slot survives only where
        // its bytes meet the load's.
        RunAccess::Shift(shift) => {
            let (low, high) = run_elements_meeting(run, shift, i64::from(bytes));
            SlotSet::Elements(low, high)
        }
        // A scaled index is distinct from an element only where the facts
        // bound it away from that element. When the index's known range
        // reaches past both ends of the run, no element is bounded away and
        // every slot stays; anything narrower is asked slot by slot.
        RunAccess::Scaled { .. } => SlotSet::All,
        // Another base in a block the run's may be: no constant gap relates
        // the two, so no slot is shown to miss the load's bytes.
        RunAccess::ScaledWide { .. } | RunAccess::Other => SlotSet::All,
    }
}

/// Whole-run separation through the bounded ownership selector or one stated
/// fact at the two address anchors. Two fact candidates already mean ambiguity:
/// never walk a member, composition, or separation bucket.
fn run_has_direct_store_separation(
    run: &CellRun,
    pointer: &Address,
    bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    let Some((run_pointer, run_bytes)) = run.live_byte_footprint() else {
        return false;
    };
    let footprint = assumptions.owned_store_footprint(pointer, bytes);
    if assumptions.access_owned_apart_from_store(&footprint, pointer, &run_pointer, run_bytes) {
        return true;
    }
    let mut candidates = assumptions.anchored_memory_separation_candidates(&run_pointer, pointer);
    crate::instrumentation::record_deterministic_work(1);
    let Some(fact) = candidates.next() else {
        return false;
    };
    if candidates.next().is_some() {
        return false;
    }
    let Some((left, right)) = fact.memory_separation() else {
        return false;
    };
    if assumptions.memory_ranges_overlap_after_base_equality(left, right)
        || assumptions.numeric_access_byte_overlap(&run_pointer, run_bytes, pointer, bytes)
            == Some(AccessByteOverlap::Overlaps)
    {
        return false;
    }
    // Cache retention is optional. Check only the selected endpoints; the
    // general membership evidence builder searches aliases after a miss.
    let contains_access = |pointer: &Address, bytes: u32, range: &MemoryRange| {
        let width = range.element_width();
        if bytes == 0 || width == 0 {
            return false;
        }
        let last = ((bytes - 1) / width) * width;
        crate::kernel::assumptions::pointer_in_memory_range_shallow_with_facts(
            pointer,
            range,
            assumptions,
        ) && (last == 0
            || crate::kernel::assumptions::pointer_in_memory_range_shallow_with_facts(
                &pointer.offset_by_bytes(last),
                range,
                assumptions,
            ))
    };
    let fits = |range, access| {
        contains_access(&run_pointer, run_bytes, range) && contains_access(pointer, bytes, access)
    };
    if fits(left, right) || fits(right, left) {
        crate::kernel::record_implicit_consulted_premises(assumptions, fact);
        true
    } else {
        false
    }
}

/// Which of `run`'s live slots a store of `bytes` bytes at `pointer` leaves
/// in place, and whether dropping the others forgot anything the store does
/// not itself replace ([`SymbolicMemory::without_possible_aliasing_cells`]).
///
/// At a constant shift from the run's base the store's bytes decide it: a
/// slot they meet is dropped, and forgotten unless the store covers all of
/// it, and every other slot keeps its value, being a different address whose
/// bytes the gap clears. A store the facts place outside the run's whole
/// span leaves every slot. A bounded symbolic store forgets its possible
/// window at once; an unplaced store forgets the whole run, regardless of its
/// value mode. One stated separation at the exact anchors may keep the whole
/// run. No range-fact search or per-slot query participates. Explicit
/// transport can recover required source loads from the recorded history.
/// Keeping a slot needs a proof its bytes are missed; dropping one only forgets.
pub(in crate::kernel) fn run_slots_kept_by_store(
    run: &CellRun,
    pointer: &Address,
    extent: impl Into<crate::kernel::AccessExtent>,
    assumptions: &PureFactContext,
) -> (SlotSet, bool) {
    let extent = extent.into();
    // A whole object of abstract type has no last byte to place: it spares a
    // run in another block, or one held apart from it whole.
    let crate::kernel::AccessExtent::Bytes(bytes) = extent else {
        let apart = matches!(run_access(run, pointer), RunAccess::DistinctBlock)
            || run
                .live_byte_footprint()
                .is_some_and(|(run_pointer, run_bytes)| {
                    let footprint = assumptions.owned_store_footprint(pointer, extent);
                    assumptions.access_owned_apart_from_store(
                        &footprint,
                        pointer,
                        &run_pointer,
                        run_bytes,
                    ) || access_byte_overlap(&run_pointer, run_bytes, pointer, extent, assumptions)
                        == AccessByteOverlap::Separate
                });
        return if apart {
            (SlotSet::All, false)
        } else {
            (SlotSet::Except(0, run.count()), true)
        };
    };
    let access = match run_access(run, pointer) {
        // Written from another name, a constant distance from the run's.
        RunAccess::Other => assumptions
            .equality_graph
            .constant_gap(pointer, run.base())
            .map_or(RunAccess::Other, RunAccess::Shift),
        access => access,
    };
    match access {
        RunAccess::DistinctBlock => (SlotSet::All, false),
        RunAccess::Shift(shift) => {
            let (low, high) = run_elements_meeting(run, shift, i64::from(bytes));
            if low >= high {
                return (SlotSet::All, false);
            }
            let width = i128::from(run.element_width()).max(1);
            let value_width = i128::from(run.value_width());
            let shift = i128::from(shift);
            let clamp = |index: i128| index.clamp(i128::from(low), i128::from(high)) as u32;
            // Fully covered slots form an interval. Only its two outside
            // intervals can lose untouched bytes; query their hole coverage
            // directly. This also handles runs whose values overlap because
            // their access width exceeds the slot stride.
            let covered_low = clamp((shift + width - 1).div_euclid(width));
            let covered_high =
                clamp((shift + i128::from(bytes) - value_width).div_euclid(width) + 1);
            crate::instrumentation::record_deterministic_work(2);
            let forgot = !run.holes().covers_range(low, covered_low)
                || !run.holes().covers_range(covered_high, high);
            (SlotSet::Except(low, high), forgot)
        }
        RunAccess::Scaled { .. } | RunAccess::ScaledWide { .. } | RunAccess::Other => {
            if run_has_direct_store_separation(run, pointer, bytes, assumptions) {
                return (SlotSet::All, false);
            }

            // The facts bound a scaled index: the store's bytes lie within
            // what the index's extremes reach, and every slot outside those
            // keeps its value. Forget the possible window as one interval,
            // including any slots a more precise per-cell search might keep.
            // The caller records their initialized bytes in compact form.
            if let RunAccess::Scaled {
                index,
                scale,
                shift,
            } = run_access(run, pointer)
                && let Some((low, high)) = assumptions.signed_interval_view(index.operand_view())
                && let (Some(first), Some(span_bytes)) = (
                    low.checked_mul(scale)
                        .and_then(|bytes| bytes.checked_add(shift)),
                    high.checked_sub(low)
                        .and_then(|span| span.checked_mul(scale))
                        .and_then(|span| span.checked_add(i64::from(bytes))),
                )
            {
                let (low, high) = run_elements_meeting(run, first, span_bytes);
                if low >= high {
                    return (SlotSet::All, false);
                }
                return (
                    SlotSet::Except(low, high),
                    !run.holes().covers_range(low, high),
                );
            }
            // Unknown values are no reason to enumerate a compact run.
            // Forget its cached contents together; initialization and the
            // recorded store history remain available to explicit proofs.
            (SlotSet::Nothing, !run.holes().covers_range(0, run.count()))
        }
    }
}

/// Which of `run`'s live slots the equal-cell scan of a load at `pointer`
/// can match: the one element the pointer names, when it names one.
///
/// `normalized` is shared by a query's runs as for
/// [`run_slots_kept_by_load_reduction`].
pub(in crate::kernel) fn run_slots_equal_to_load(
    run: &CellRun,
    pointer: &Address,
    normalized: &std::cell::OnceCell<Address>,
    assumptions: &PureFactContext,
) -> (SlotSet, RuleAnswer) {
    let normalized =
        normalized.get_or_init(|| pointer_with_exact_index_constants(pointer, assumptions));
    let set = match run_access(run, normalized) {
        RunAccess::DistinctBlock => SlotSet::Nothing,
        RunAccess::Shift(shift) => {
            let width = i64::from(run.element_width()).max(1);
            if shift.rem_euclid(width) != 0 {
                return (SlotSet::Nothing, RuleAnswer::Sound);
            }
            let index = shift.div_euclid(width);
            match u32::try_from(index) {
                Ok(index) if index < run.count() => SlotSet::Elements(index, index + 1),
                _ => SlotSet::Nothing,
            }
        }
        // A symbolic index names an element only where a fact fixes it, which
        // the exact-constant rewrite above already applied; another spelling
        // names one only through a stated alias. One hop of each is what the
        // per-cell ladder's first rungs read, and only those are asked.
        RunAccess::Scaled { .. } | RunAccess::ScaledWide { .. } | RunAccess::Other => assumptions
            .exact_pointer_aliases(normalized)
            .cloned()
            .chain(assumptions.exact_pointer_offset_aliases(normalized))
            .find_map(|alias| {
                crate::instrumentation::record_deterministic_work(1);
                let alias = pointer_with_exact_index_constants(&alias, assumptions);
                let RunAccess::Shift(shift) = run_access(run, &alias) else {
                    return None;
                };
                let width = i64::from(run.element_width()).max(1);
                if shift.rem_euclid(width) != 0 {
                    return None;
                }
                u32::try_from(shift.div_euclid(width))
                    .ok()
                    .filter(|index| *index < run.count())
                    .map(|index| SlotSet::Elements(index, index + 1))
            })
            // A stated alias is filed under the exact pointer it names, so
            // `id` reaches the run's base `p` but `id + 8` reaches nothing,
            // although the graph already holds `id + 8 == p + 8`: the
            // per-cell ladder answers that pair by `pointers_known_equal`,
            // and a run must name the same slot its cells would. Re-express
            // the load in the run's own block through the trusted affine
            // class relation, one keyed query that enumerates no class
            // member, and read the slot from the byte shift as above.
            .or_else(|| {
                if normalized.base == run.base().base {
                    return None;
                }
                crate::instrumentation::record_deterministic_work(1);
                let aligned = assumptions
                    .equality_graph
                    .pointer_in_block(normalized, &run.base().base)?;
                let RunAccess::Shift(shift) = run_access(run, &aligned) else {
                    return None;
                };
                let width = i64::from(run.element_width()).max(1);
                if shift.rem_euclid(width) != 0 {
                    return None;
                }
                u32::try_from(shift.div_euclid(width))
                    .ok()
                    .filter(|index| *index < run.count())
                    .map(|index| SlotSet::Elements(index, index + 1))
            })
            .unwrap_or(SlotSet::Nothing),
    };
    // A `Shift` names one address exactly, by the byte arithmetic every slot
    // shares; the per-cell ladder may miss a regrouped spelling of it. A
    // symbolic index no fact fixes is equal to no single element, so no slot
    // is the load's value; the load stays symbolic, which is its value too.
    (set, RuleAnswer::Sound)
}

/// Which of `run`'s live slots the load-canonical projection keeps: slots an
/// access at `pointer` can observe and that no constant gap keeps apart from
/// it (see [`cell_disjoint_from_load_by_constant_offset`]).
pub(in crate::kernel) fn run_slots_kept_by_load_projection(
    run: &CellRun,
    pointer: &Address,
) -> (SlotSet, RuleAnswer) {
    (
        run_slots_kept_by_load_projection_set(run, pointer),
        RuleAnswer::Exact,
    )
}

fn run_slots_kept_by_load_projection_set(run: &CellRun, pointer: &Address) -> SlotSet {
    if !run.base().base.observable_by_load(&pointer.base) {
        return SlotSet::Nothing;
    }
    if run.base().base != pointer.base {
        return SlotSet::All;
    }
    match run_access(run, pointer) {
        RunAccess::Shift(shift) => {
            let (low, high) =
                run_elements_meeting(run, shift, crate::kernel::widest_access_bytes());
            SlotSet::Elements(low, high)
        }
        RunAccess::DistinctBlock
        | RunAccess::Scaled { .. }
        | RunAccess::ScaledWide { .. }
        | RunAccess::Other => SlotSet::All,
    }
}

/// True when a cached cell provably cannot alias the loaded pointer because
/// both offsets share the same non-constant atoms and their constant byte
/// intervals are disjoint. This needs no assumptions, so canonicalization may
/// drop the cell.
///
/// The cell contributes the real width of the value stored in it, taken from
/// [`ProgramValue::byte_width`] rather than from a second width table here: an
/// `int64`, a `uint64`, a `double` and an LP64 pointer are eight bytes, and a
/// cell whose width this function guessed too small would be dropped while
/// the load still reads part of it.
///
/// The load is named here by its address alone, so it contributes
/// [`widest_access_bytes`]. That is the only sound reading of an unknown
/// width here: dropping a cell makes two states compare equal at this
/// load, so every byte the load might read has to be considered. An
/// eight-byte load at the loaded pointer covers the four bytes above it, and
/// a fixed four here reported a cell exactly four bytes above the load as
/// disjoint from it.
fn cell_disjoint_from_load_by_constant_offset(
    cell_pointer: &Address,
    width: u32,
    load_pointer: &Address,
) -> bool {
    // Offsets are only comparable inside one block. Two blocks that may be
    // the same object still carry unrelated bases — a parameter may point at
    // `g[1]` — so a constant byte shift proves nothing between them.
    if cell_pointer.base != load_pointer.base {
        return false;
    }
    let (cell_atoms, cell_shift) = offset_atoms_and_constant(&cell_pointer.offset);
    let (load_atoms, load_shift) = offset_atoms_and_constant(&load_pointer.offset);
    if cell_atoms != load_atoms {
        return false;
    }
    // A `Void` cell holds no bytes, so it spans no interval to compare.
    let cell_width = i64::from(width);
    if cell_width == 0 {
        return false;
    }
    crate::kernel::byte_intervals_disjoint(
        cell_shift,
        cell_width,
        load_shift,
        crate::kernel::widest_access_bytes(),
    )
}

/// What one access's bytes do to another's, where an address ladder is about
/// to be used to answer the byte question.
///
/// Separation is a question about bytes, and every address ladder in the
/// kernel answers a different one: whether two *addresses* denote different
/// locations. `p + 1` is a different address from `p` under every test there
/// is, and a one-byte write there still overwrites the second byte of a
/// four-byte read at `p`. So a ladder may only stand in for the byte question
/// where the gap it establishes clears both accesses, and this is the one
/// place that decides whether it does.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum AccessByteOverlap {
    /// The two accesses provably share a byte. No address ladder may speak:
    /// they touch the same storage whatever their addresses are called.
    Overlaps,
    /// The two accesses provably share no byte, or the gap a ladder
    /// establishes is wide enough that neither can reach the other.
    Separate,
    /// Neither is shown. A ladder proving the addresses differ still says
    /// nothing about the bytes, so it may not stand in for this.
    Unknown,
}

/// Whether the `left_bytes` bytes at `left` reach the `right_bytes` bytes at
/// `right`.
///
/// Two accesses in blocks proven distinct never share a byte, whatever their
/// widths. Within one block it comes down to the gap the offsets guarantee:
///
/// - Both offsets constant: the exact interval test decides it, in both
///   directions. This is taken first, because provable overlap is the answer
///   however clean the addresses look — `+4` inside an eight-byte element is
///   a sub-element shift that the element-width rule below reports as a clean
///   element width.
/// - Offsets that differ by a whole element of a common width: an address
///   ladder proving the element indices differ guarantees a gap of at least
///   that element width. Which access has to fit inside that gap depends on
///   what the ladder knows. A bare disequality leaves the direction open, so
///   both accesses must fit: an eight-byte load at element `i` of a
///   four-byte-scaled pointer reaches into element `i + 1`, and `i != j`
///   does not rule out `j == i + 1`. A strict order fixes the direction, and
///   then only the *lower* access has to fit — the upper one extends away
///   from the gap, so its width cannot close it.
/// - Anything else: the gap is unknown, and an unknown gap separates nothing.
///
/// An address sitting part-way into an element has no element index at all,
/// so it declines the ladder rather than rounding onto an element boundary:
/// a store at `a[j] + 4` lands inside `a[i]` when `j == i`, though a ladder
/// proving `i != j` would separate the indices happily enough.
pub(in crate::kernel) fn access_byte_overlap(
    left: &Address,
    left_bytes: impl Into<crate::kernel::AccessExtent>,
    right: &Address,
    right_bytes: impl Into<crate::kernel::AccessExtent>,
    assumptions: &PureFactContext,
) -> AccessByteOverlap {
    let (left_extent, right_extent) = (left_bytes.into(), right_bytes.into());
    if symbolic_fields_apart(left, left_extent, right, right_extent) {
        return AccessByteOverlap::Separate;
    }
    // A whole object of abstract size has no byte count: it is apart from
    // another access by the layout rule above, or as a range held separate
    // from the other's by a separation fact.
    let (Some(left_bytes), Some(right_bytes)) = (left_extent.bytes(), right_extent.bytes()) else {
        if left_extent == crate::kernel::AccessExtent::Bytes(0)
            || right_extent == crate::kernel::AccessExtent::Bytes(0)
        {
            return AccessByteOverlap::Separate;
        }
        let decided = assumptions
            .memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                &MemoryRange::of_access(left, left_extent),
                &MemoryRange::of_access(right, right_extent),
            );
        return if decided {
            AccessByteOverlap::Separate
        } else {
            AccessByteOverlap::Unknown
        };
    };
    if let Some(overlap) = assumptions
        .numeric_access_byte_overlap(left, left_bytes, right, right_bytes)
        .or_else(|| exact_access_byte_overlap(left, left_bytes, right, right_bytes))
    {
        return overlap;
    }
    if one_element_gap_separates_bytes(left, left_bytes, right, right_bytes, assumptions) {
        AccessByteOverlap::Separate
    } else {
        AccessByteOverlap::Unknown
    }
}

/// Exact byte geometry only: no fact search, address-inequality ladder, or
/// memory history. Suitable for admitting one select-over-store graph edge.
pub(in crate::kernel) fn exact_access_byte_overlap(
    left: &Address,
    left_bytes: impl Into<crate::kernel::AccessExtent>,
    right: &Address,
    right_bytes: impl Into<crate::kernel::AccessExtent>,
) -> Option<AccessByteOverlap> {
    let (left_extent, right_extent) = (left_bytes.into(), right_bytes.into());
    if left.blocks_proven_distinct(right)
        || symbolic_fields_apart(left, left_extent, right, right_extent)
    {
        return Some(AccessByteOverlap::Separate);
    }
    let (Some(left_bytes), Some(right_bytes)) = (left_extent.bytes(), right_extent.bytes()) else {
        return None;
    };
    let shift = constant_byte_shift(left, right)?;
    Some(
        if crate::kernel::byte_intervals_disjoint(
            shift,
            i64::from(left_bytes),
            0,
            i64::from(right_bytes),
        ) {
            AccessByteOverlap::Separate
        } else {
            AccessByteOverlap::Overlaps
        },
    )
}

/// Whether two accesses are in distinct fields of one object of a symbolic
/// layout, each reaching no further than its field: distinct fields never
/// share a byte, by the layout's rule, decided by lookup on the two fields.
pub(in crate::kernel) fn symbolic_fields_apart(
    left: &Address,
    left_extent: crate::kernel::AccessExtent,
    right: &Address,
    right_extent: crate::kernel::AccessExtent,
) -> bool {
    if left.base != right.base {
        return false;
    }
    // A term field starts at or after the fixed prefix, so an access inside
    // the prefix of the same object misses it.
    let prefix_apart = |field_side: &Address,
                        field_extent: crate::kernel::AccessExtent,
                        other: &Address,
                        other_extent: crate::kernel::AccessExtent| {
        let Some((rest, layout, field)) =
            crate::kernel::SymbolicLayoutName::field_displacement(&field_side.offset)
        else {
            return false;
        };
        layout.within_field(field, field_extent)
            && crate::kernel::SymbolicLayoutName::constant_displacement(rest, &other.offset)
                .is_some_and(|offset| layout.within_prefix(offset, other_extent))
    };
    if prefix_apart(left, left_extent, right, right_extent)
        || prefix_apart(right, right_extent, left, left_extent)
    {
        return true;
    }
    let (Some((left_rest, left_layout, left_field)), Some((right_rest, right_layout, right_field))) = (
        crate::kernel::SymbolicLayoutName::field_displacement(&left.offset),
        crate::kernel::SymbolicLayoutName::field_displacement(&right.offset),
    ) else {
        return false;
    };
    left_layout == right_layout
        && left_field != right_field
        && left_rest == right_rest
        && left_layout.within_field(left_field, left_extent)
        && right_layout.within_field(right_field, right_extent)
}

/// The constant byte distance from `base` to `pointer`, when exact byte
/// geometry knows one: the shift [`exact_access_byte_overlap`] decides from.
pub(in crate::kernel) fn constant_byte_shift(pointer: &Address, base: &Address) -> Option<i64> {
    exact_constant_byte_shift(pointer, base).or_else(|| constant_byte_shift_between(pointer, base))
}

/// The element-width half of [`access_byte_overlap`]: whether the gap an
/// address ladder can establish between two same-block offsets is wide enough
/// to clear both accesses. See that function's note for which access has to
/// fit and why the direction matters.
fn one_element_gap_separates_bytes(
    left: &Address,
    left_bytes: u32,
    right: &Address,
    right_bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    if left.base != right.base {
        // Two addresses in different blocks are separated by the block
        // ladder, which needs no width: distinct objects share no byte.
        return true;
    }
    // Two offsets whose difference is a multiple of some stride at least as
    // wide as both accesses are separated by the inequality alone: a
    // nonzero multiple of the stride is at least the stride away. This is
    // what clears the `int32` field at `s + 8x + 4` from the one at `s + 4`,
    // and declines a byte at `p + 5` against the `int32` at `p + 4k`, whose
    // difference `4k - 5` has no stride but one.
    if offset_difference_stride(&left.offset, &right.offset)
        .is_some_and(|stride| i64::from(left_bytes.max(right_bytes)) <= stride)
    {
        return true;
    }
    // Cancelling a shared additive base is what lets two indexed addresses be
    // compared, and a pair with no base to cancel — `a + 4` against `a[i]`,
    // where one side is a bare constant and the other a bare scaled index —
    // had nothing to cancel and so was declined. Their own offsets are the
    // indices in that case, and reading them is sound for the same reason
    // the cancelled pair's are: `element_index_from_offset` answers only
    // where every leaf contributes a whole multiple of the element width, so
    // two offsets it answers for are both multiples of that width, and two
    // different multiples of `w` are at least `w` apart. That is the gap this
    // rule measures, and it needs no index arithmetic to establish.
    let Some((left_index, right_index, element_width)) = common_base_element_indices(left, right)
        .or_else(|| element_indices_of(&left.offset, &right.offset))
    else {
        return false;
    };
    let element_width = i64::from(element_width);
    // The direction-free answer first: when both accesses fit in an element,
    // no direction can make them overlap, and no order query is needed.
    if i64::from(left_bytes.max(right_bytes)) <= element_width {
        return true;
    }
    // Only a known direction can separate them now. Ask for it in the order
    // that puts the narrower requirement first.
    let strictly_below = |low: &SharedMachineIntegerTerm, high: &SharedMachineIntegerTerm| {
        let condition = crate::kernel::assumptions::index_comparison(
            CompareRelation::LessThan,
            low.operand_view(),
            high.operand_view(),
        );
        // This preliminary byte-gap check runs inside memory-history walks.
        // Even a recorded-order graph walk grows with ambient facts. Read
        // one stated order only; a proof can establish that order explicitly
        // before requesting preservation across a store.
        assumptions.selected_stored_comparison_value(&condition) == Some(true)
    };
    let lower_access_bytes = if strictly_below(&left_index, &right_index) {
        left_bytes
    } else if strictly_below(&right_index, &left_index) {
        right_bytes
    } else {
        return false;
    };
    i64::from(lower_access_bytes) <= element_width
}

/// The stride every value of `left - right` is a multiple of, when the two
/// offsets have one and are not provably equal: the greatest common divisor
/// of the element widths of their symbolic scaled summands and of their
/// constant difference, after cancelling summands both sides share.
///
/// An `AddressOffset` is an exact `i64` sum, and a scaled summand is its
/// index sign- or zero-extended times its width, so each symbolic summand
/// contributes a multiple of its width whatever the index is. An opaque
/// offset variable that does not cancel has no stride, and so has the pair.
/// A difference that is a constant is left to exact geometry (`None`), as is
/// a difference with no summand at all, which is the equal pair.
fn offset_difference_stride(left: &AddressOffset, right: &AddressOffset) -> Option<i64> {
    fn summands<'a>(offset: &'a AddressOffset, into: &mut Vec<&'a AddressOffset>) {
        match offset.view() {
            OffsetView::Add(left, right) => {
                summands(left, into);
                summands(right, into);
            }
            _ => into.push(offset),
        }
    }
    fn gcd(a: i64, b: i64) -> i64 {
        let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
        while b != 0 {
            (a, b) = (b, a % b);
        }
        i64::try_from(a).unwrap_or(i64::MAX)
    }
    let mut left_summands = Vec::new();
    summands(left, &mut left_summands);
    let mut right_summands = Vec::new();
    summands(right, &mut right_summands);
    // Cancel summands both sides share, one occurrence for one.
    left_summands.retain(|summand| {
        if let Some(position) = right_summands.iter().position(|other| other == summand) {
            right_summands.swap_remove(position);
            false
        } else {
            true
        }
    });
    let mut constant = 0i64;
    let mut stride = 0i64;
    let mut symbolic = false;
    for (summand, sign) in left_summands
        .iter()
        .map(|summand| (*summand, 1i64))
        .chain(right_summands.iter().map(|summand| (*summand, -1i64)))
    {
        match summand.view() {
            OffsetView::Constant(value) => {
                constant = constant.checked_add(sign.checked_mul(value)?)?;
            }
            OffsetView::Variable(_) => return None,
            OffsetView::Int32Scaled {
                index: value,
                byte_width,
            } => {
                match value
                    .operand_view()
                    .word32_constant()
                    .map(|value| i64::from(value as i32))
                {
                    Some(index) => {
                        constant = constant
                            .checked_add(sign.checked_mul(index.checked_mul(byte_width)?)?)?;
                    }
                    None => {
                        symbolic = true;
                        stride = gcd(stride, byte_width);
                    }
                }
            }
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned,
            } => {
                let index = if unsigned {
                    value
                        .operand_view()
                        .uint64_constant()
                        .and_then(|index| i64::try_from(index).ok())
                } else {
                    value.operand_view().int64_constant()
                };
                match index {
                    Some(index) => {
                        constant = constant
                            .checked_add(sign.checked_mul(index.checked_mul(byte_width)?)?)?;
                    }
                    None => {
                        symbolic = true;
                        stride = gcd(stride, byte_width);
                    }
                }
            }
            OffsetView::Add(..) => unreachable!("summands are not sums"),
        }
    }
    if !symbolic {
        return None;
    }
    let stride = gcd(stride, constant);
    (stride > 0).then_some(stride)
}

/// The exact byte distance from `base` to `pointer`, when their offsets are
/// the same non-constant summands plus different constants.
///
/// A pointer offset is a mathematical `i64` sum, so two offsets with the same
/// multiset of non-constant summands differ by exactly the difference of their
/// constant parts, whatever those summands are: an `int64` scaled index, an
/// opaque offset variable, or an `int32` scaled index alike. Each summand is
/// kept whole. In particular an `int32` index `i + 1` is not split into
/// `i` plus one element: `sext(i + 1)` is `sext(i) + 1` only when the int32
/// addition does not wrap, which nothing here knows. A constant sum that
/// leaves `i64` has no answer.
fn exact_constant_byte_shift(pointer: &Address, base: &Address) -> Option<i64> {
    fn summands(offset: &AddressOffset, atoms: &mut Vec<AddressOffset>, shift: &mut Option<i64>) {
        match offset.view() {
            OffsetView::Add(left, right) => {
                summands(left, atoms, shift);
                summands(right, atoms, shift);
            }
            OffsetView::Constant(value) => {
                *shift = shift.and_then(|shift| shift.checked_add(value));
            }
            OffsetView::Int32Scaled { index, byte_width } => {
                match index
                    .operand_view()
                    .word32_constant()
                    .map(|value| i64::from(value as i32))
                {
                    Some(value) => {
                        *shift = shift
                            .zip(value.checked_mul(byte_width))
                            .and_then(|(shift, bytes)| shift.checked_add(bytes));
                    }
                    None => atoms.push(offset.clone()),
                }
            }
            OffsetView::Variable(_) | OffsetView::Int64Scaled { .. } => atoms.push(offset.clone()),
        }
    }
    if pointer.base != base.base {
        return None;
    }
    let mut pointer_atoms = Vec::new();
    let mut pointer_shift = Some(0);
    summands(&pointer.offset, &mut pointer_atoms, &mut pointer_shift);
    let mut base_atoms = Vec::new();
    let mut base_shift = Some(0);
    summands(&base.offset, &mut base_atoms, &mut base_shift);
    pointer_atoms.sort();
    base_atoms.sort();
    (pointer_atoms == base_atoms)
        .then(|| pointer_shift?.checked_sub(base_shift?))
        .flatten()
}

/// The constant byte distance from `base` to `pointer`, when the two
/// addresses differ by a constant.
fn constant_byte_shift_between(pointer: &Address, base: &Address) -> Option<i64> {
    shared_pointer_byte_offset_from_base(pointer, base)
        .and_then(|index| crate::kernel::assumptions::signed_index_constant(index.operand_view()))
}

/// The bytes a store covers, as non-constant offset atoms plus a constant
/// byte interval, for the cells of the same block to be compared against.
/// `None` where the write has no constant span to compare.
pub(in crate::kernel) struct StoreByteInterval {
    atoms: Vec<AddressOffset>,
    shift: i64,
    bytes: i64,
}

impl StoreByteInterval {
    pub(in crate::kernel) fn of(write_pointer: &Address, write_bytes: u32) -> Option<Self> {
        (write_bytes > 0).then(|| {
            let (atoms, shift) = offset_atoms_and_constant(&write_pointer.offset);
            Self {
                atoms,
                shift,
                bytes: i64::from(write_bytes),
            }
        })
    }

    /// Whether this store provably overwrites bytes the cell occupies.
    ///
    /// Both widths are exact: the store's comes from the value it writes and
    /// the cell's from the value it holds, so this decides bytes rather than
    /// bounding them by the widest scalar. It is deliberately a different
    /// question from the address-separation checks it is used beside, which
    /// answer whether two *addresses* denote different locations: `p` and
    /// `p + 4` are different addresses, and a one-byte write at `p + 4`
    /// still overwrites part of an `int64` cell at `p`.
    pub(in crate::kernel) fn overwrites(
        &self,
        cell_pointer: &Address,
        cell_value: &ProgramValue,
    ) -> bool {
        let cell_width = i64::from(cell_value.byte_width());
        self.overwrites_bytes(cell_pointer, cell_width)
    }

    pub(in crate::kernel) fn overwrites_typed(
        &self,
        cell_pointer: &Address,
        cell_type: ProgramType,
    ) -> bool {
        self.overwrites_bytes(cell_pointer, i64::from(cell_type.byte_width()))
    }

    /// Whether this store writes *every* byte the cell occupies.
    ///
    /// This is the difference between a cell that is stale and a cell that is
    /// forgotten. A store that covers the cell completely replaces exactly
    /// what dropping the cell lost, so the state it produces still says
    /// everything about the state it describes. A store that covers only some
    /// of the cell's bytes leaves the rest at values nothing records any more:
    /// the byte written into the middle of an `int64` is in the result, and
    /// the other seven bytes are knowledge the result no longer has. Calling
    /// that partial case stale let the produced state claim to be the state
    /// before the store.
    pub(in crate::kernel) fn overwrites_completely(
        &self,
        cell_pointer: &Address,
        cell_value: &ProgramValue,
    ) -> bool {
        self.covers_bytes(cell_pointer, i64::from(cell_value.byte_width()))
    }

    pub(in crate::kernel) fn overwrites_typed_completely(
        &self,
        cell_pointer: &Address,
        cell_type: ProgramType,
    ) -> bool {
        self.covers_bytes(cell_pointer, i64::from(cell_type.byte_width()))
    }

    fn covers_bytes(&self, cell_pointer: &Address, cell_width: i64) -> bool {
        if cell_width == 0 {
            return false;
        }
        let (cell_atoms, cell_shift) = offset_atoms_and_constant(&cell_pointer.offset);
        if cell_atoms != self.atoms {
            return false;
        }
        self.shift <= cell_shift
            && cell_shift
                .checked_add(cell_width)
                .is_some_and(|cell_end| self.shift.checked_add(self.bytes) >= Some(cell_end))
    }

    fn overwrites_bytes(&self, cell_pointer: &Address, cell_width: i64) -> bool {
        if cell_width == 0 {
            return false;
        }
        let (cell_atoms, cell_shift) = offset_atoms_and_constant(&cell_pointer.offset);
        if cell_atoms != self.atoms {
            return false;
        }
        !crate::kernel::byte_intervals_disjoint(cell_shift, cell_width, self.shift, self.bytes)
    }
}

// A word32 cell can lend its exact operand under the same admission
// check used for its program descriptor. Keep pointer evidence, failed
// projections and the remaining domains on their original route.
fn retained_cell_source(
    cell_pointer: &Address,
    value: &crate::kernel::StoredMemoryValue,
) -> Option<SharedMemory> {
    use crate::kernel::primitives::{RetainedInt32, RetainedUInt32};
    if !value.has_pointer_integer_payload()
        && let Some(root) = value.value().shared()
    {
        if RetainedInt32::accepts_exact_root(root) {
            return materialized_operand_source(
                cell_pointer,
                MachineOperandView::Shared(root),
                crate::kernel::LoadKind::Int32,
            );
        }
        // The unsigned cell does not select a signed load variable.
        if RetainedUInt32::accepts_exact_root(root) {
            return None;
        }
    }
    materialized_cell_source(cell_pointer, value.native())
}

/// The source state a materialization cell stands for: a cell at `p`
/// whose value is `load(source, p)`, or — with terms canonical at creation —
/// the load variable registered for a load of `p`, whose source the registry
/// records. Materialization changes which cells are concrete, not what the
/// load means.
fn materialized_cell_source(cell_pointer: &Address, value: &ProgramValue) -> Option<SharedMemory> {
    let operand = match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        numeric @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (point, pointer, kind) =
                numeric.written_integer_operand()?.1.written_read_point()?;
            return (pointer == *cell_pointer && kind.reads_value(value))
                .then(|| point.seen_memory());
        }
        ProgramValue::Int32(word) => word.operand_view(),
        ProgramValue::Bool(bits) => bits.operand_view(),
        float @ (ProgramValue::Float32(_) | ProgramValue::Float64(_)) => {
            use crate::kernel::FloatOperandView;
            match FloatOperandView::from_value(float)?.scalar_operand() {
                Err(word) => word,
                Ok(FloatOperandView::Shared(root)) => {
                    if let Some((point, address, kind)) = root.float_read_parts() {
                        return (address == cell_pointer && kind.reads_value(value))
                            .then(|| point.seen_memory());
                    }
                    // Registered load variables share the lookup below.
                    if !matches!(root.node(), crate::kernel::KernelTermNode::Variable(_)) {
                        return None;
                    }
                    MachineOperandView::Shared(root)
                }
            }
        }
        // A pointer cell is a materialization when it holds the pointer a
        // typed load of this same cell produces (`symbolic_pointer_load`):
        // that read's own name, which records the complete value and
        // provenance of reading the cell's bytes in its defining memory. A
        // pointer given a symbolic identity, or one loaded from another cell,
        // is a write and never qualifies.
        ProgramValue::Pointer(value) => {
            let read = value.address().as_loaded_value()?;
            return (matches!(read.displacement.view(), OffsetView::Constant(0))
                && read.defining_address == *cell_pointer)
                .then(|| read.point.seen_memory());
        }
        ProgramValue::Parameter(_) => return None,
        ProgramValue::Void | ProgramValue::UInt32(_) => return None,
    };
    materialized_operand_source(
        cell_pointer,
        operand,
        crate::kernel::LoadKind::of_value(value)?,
    )
}

fn materialized_operand_source(
    cell_pointer: &Address,
    operand: MachineOperandView<'_>,
    expected: crate::kernel::LoadKind,
) -> Option<SharedMemory> {
    let read;
    let (point, pointer, kind) = match operand.written_read_parts() {
        Some(parts) => parts,
        None => {
            let variable = operand.variable()?;
            if !crate::kernel::eval::is_load_variable(variable) {
                return None;
            }
            read = crate::kernel::eval::registered_load_read_for_variable(variable)?;
            read.written_read_parts()
        }
    };
    // A narrower or differently signed read in the cell does not name its value.
    (pointer == cell_pointer && kind == expected).then(|| point.seen_memory())
}

pub(in crate::kernel) fn memories_match_for_pointer_load_under_assumptions(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
    load_bytes: impl Into<AccessExtent>,
    assumptions: &PureFactContext,
) -> bool {
    let load_bytes = load_bytes.into();
    if memories_match_for_pointer_load(left, right, pointer) {
        return true;
    }
    if pointer.base.is_local_block() {
        return false;
    }
    if !state_objects_agree(left, right, pointer) {
        return false;
    }

    left.differing_cell_pointers_meeting_load(right, pointer, load_bytes)
        .into_iter()
        .filter(|cell_pointer| cell_is_observable_by_load(cell_pointer, pointer))
        .all(|cell_pointer| {
            crate::instrumentation::measure_operation(
                "kernel",
                "resource context equality",
                "state comparison: bounded alias",
                || {
                    differing_cell_bytes_miss_the_load(
                        left,
                        right,
                        &cell_pointer,
                        pointer,
                        load_bytes,
                        assumptions,
                    ) && pointers_proven_distinct_for_memory_resolution(
                        &cell_pointer,
                        pointer,
                        assumptions,
                    )
                },
            )
        })
}

#[cfg(test)]
#[test]
fn offset_resolution_does_not_promote_wrapped_index_equality() {
    use crate::kernel::KernelTerm;
    use crate::kernel::test_terms::{
        folded_add, int32_literal, int32_var, root_condition, scale_int32_root,
    };
    let i = int32_var(Variable(90_001));
    let j = int32_var(Variable(90_002));
    let k = int32_var(Variable(90_003));
    let scaled = |index: KernelTerm| scale_int32_root(index, 4);
    let sum = AddressOffset::raw_add(scaled(i.clone()), scaled(j.clone()));
    let other = scaled(k.clone());
    let index_sum = folded_add(i.clone(), j.clone());
    let assumptions = PureFactContext::new()
        .assume_condition_field(
            root_condition::int32_equal(index_sum.clone(), k.clone()),
            true,
        )
        .assume_condition_field(
            root_condition::int32_equal(i.clone(), int32_literal(i32::MAX as u32)),
            true,
        )
        .assume_condition_field(
            root_condition::int32_equal(j.clone(), int32_literal(1)),
            true,
        )
        .assume_condition_field(
            root_condition::int32_equal(k.clone(), int32_literal(i32::MIN as u32)),
            true,
        );
    assert_eq!(
        assumptions
            .decide_boolean_operand(root_condition::int32_equal(index_sum, k).producer_view()),
        Some(true)
    );
    assert_ne!(
        pointer_offsets_equal_for_memory_resolution(&sum.clone(), &other, &assumptions),
        Some(true)
    );
    assert_ne!(
        assumptions.decide_boolean_operand(
            StoredConditionTerm::address_offset_equal(&sum, &other).producer_view()
        ),
        Some(true)
    );
}

#[cfg(test)]
#[test]
fn offset_resolution_accepts_exact_index_equalities_at_each_width() {
    use crate::kernel::KernelTerm;
    use crate::kernel::test_terms::{
        folded_add, int32_literal, int32_var, root_condition, scale_int32_root,
    };
    let i = int32_var(Variable(90_011));
    let j = int32_var(Variable(90_012));
    let k = int32_var(Variable(90_013));
    let index_sum = folded_add(i.clone(), j.clone());
    let fact = root_condition::int32_equal(index_sum, k.clone());
    let symbolic = PureFactContext::new().assume_condition_field(fact.clone(), true);
    let exact = symbolic
        .clone()
        .assume_condition_field(
            root_condition::int32_equal(i.clone(), int32_literal(2)),
            true,
        )
        .assume_condition_field(
            root_condition::int32_equal(j.clone(), int32_literal(3)),
            true,
        )
        .assume_condition_field(
            root_condition::int32_equal(k.clone(), int32_literal(5)),
            true,
        );
    for width in [1, 4, 8] {
        let scaled = |index: KernelTerm| scale_int32_root(index, width);
        let sum = AddressOffset::raw_add(scaled(i.clone()), scaled(j.clone()));
        let other = scaled(k.clone());
        assert_ne!(
            pointer_offsets_equal_for_memory_resolution(&sum.clone(), &other, &symbolic),
            Some(true),
            "an index equality alone cannot prove the exact offset at width {width}"
        );
        assert_eq!(
            pointer_offsets_equal_for_memory_resolution(&sum.clone(), &other, &exact),
            Some(true),
            "a proven nonwrapping sum should retain offset equality at width {width}"
        );
    }
}

#[cfg(test)]
#[test]
fn mixed_index_offsets_require_exact_observations_and_matching_strides() {
    use crate::kernel::test_terms::{
        int32_var, integer_observation, legacy_cast, root_condition, scale_int32_root,
        scale_int64_root,
    };
    use crate::kernel::{MachineCastSpelling, MachineIntegerType};
    let wide = int32_var(Variable(81001));
    let narrow = int32_var(Variable(81002));
    let observed_wide = integer_observation(MachineIntegerType::UInt64, wide.clone()).unwrap();
    let observed_narrow = integer_observation(MachineIntegerType::Int32, narrow.clone()).unwrap();
    let fact = crate::kernel::IntegerComparisonOperator::Equal
        .written(observed_wide.clone().into(), observed_narrow.clone().into());
    let native = |width| scale_int64_root(wide.clone(), width, true);
    let signed = |width| scale_int32_root(narrow.clone(), width);
    let empty = PureFactContext::new();
    let checked = empty.clone().assume_condition_field(fact.clone(), true);
    for width in [1, 2, 4, 8, 16] {
        for (left, right) in [
            (native(width), signed(width)),
            (signed(width), native(width)),
        ] {
            assert_eq!(
                pointer_offsets_equal_for_memory_resolution(&left, &right, &empty),
                None
            );
            assert_eq!(
                pointer_offsets_equal_for_memory_resolution(&left, &right, &checked),
                Some(true)
            );
            let common = scale_int32_root(int32_var(Variable(81003)), 4);
            assert_eq!(
                pointer_offsets_equal_for_memory_resolution(
                    &AddressOffset::add(common.clone(), left),
                    &AddressOffset::add(common, right),
                    &checked
                ),
                Some(true)
            );
        }
    }
    let reversed = empty.clone().assume_condition_field(
        crate::kernel::IntegerComparisonOperator::Equal
            .written(observed_narrow.into(), observed_wide.into()),
        true,
    );
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&native(1), &signed(1), &reversed),
        Some(true)
    );
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&native(1), &signed(4), &checked),
        None
    );
    let denied = empty.clone().assume_condition_field(fact, false);
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(&native(1), &signed(1), &denied),
        None
    );
    let truncated = empty.assume_condition_field(
        root_condition::int32_equal(
            legacy_cast(MachineCastSpelling::UInt32From64, wide.clone()),
            narrow.clone(),
        ),
        true,
    );
    assert_ne!(
        pointer_offsets_equal_for_memory_resolution(&native(1), &signed(1), &truncated),
        Some(true)
    );
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(
            &AddressOffset::constant(4294967296).clone(),
            &AddressOffset::constant(0).clone(),
            &truncated
        ),
        Some(false)
    );
    assert_eq!(
        pointer_offsets_equal_for_memory_resolution(
            &AddressOffset::constant(4294967295).clone(),
            &AddressOffset::constant(-1).clone(),
            &truncated
        ),
        Some(false)
    );
}

#[test]
fn external_load_projection_retains_aliases_across_cell_updates() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointers = [
        AddressBase::Symbolic(Variable(998_900)),
        AddressBase::ExternalArgument,
        AddressBase::ExternalObject(Variable(998_901)),
        AddressBase::Concrete("global:projection".into()),
        AddressBase::Concrete("local:projection".into()),
        AddressBase::Heap(998_902),
        AddressBase::Temporary(998_903),
    ]
    .map(|block| Address::new(block, AddressOffset::constant(0)));
    let mut memory = SymbolicMemory::new();
    for pointer in &pointers {
        memory = memory.store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        );
    }
    for load in [&pointers[1], &pointers[2]] {
        let projected = canonical_memory_for_pointer_load(&memory, load);
        for pointer in &pointers {
            assert_eq!(
                projected.has_known_cell_at(pointer),
                pointer.base.observable_by_load(&load.base),
                "{pointer:?} through {load:?}"
            );
        }
    }
    for (_, cell) in memory.cells.concrete().iter() {
        assert!(!cell.value().shared().unwrap().has_boxed_machine_output());
    }
    let updated = memory.clone().store(
        pointers[0].clone(),
        crate::kernel::test_terms::int32_literal_value(9),
    );
    let projected = canonical_memory_for_pointer_load(&updated, &pointers[1]);
    assert_eq!(
        projected.known_value(&pointers[0]),
        Some(crate::kernel::test_terms::int32_literal_value(9))
    );
    let removed = updated.without_cell(&pointers[0]);
    let projected = canonical_memory_for_pointer_load(&removed, &pointers[1]);
    assert!(!projected.has_known_cell_at(&pointers[0]));
    let original = canonical_memory_for_pointer_load(&memory, &pointers[1]);
    assert_eq!(
        original.known_value(&pointers[0]),
        Some(crate::kernel::test_terms::int32_literal_value(7))
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/reasoning/memory_resolution.rs");
}

#[cfg(test)]
mod retained_endpoint_tests {
    use super::*;
    use crate::kernel::test_terms::{
        folded_add, int32_literal, int32_var, read_word, root_condition,
    };
    use crate::kernel::{KernelTermExport, MachineOperandView as V};

    /// Typed endpoints decide equality by the memory and arithmetic rules,
    /// without exporting a written word. The equal pairs of each context are
    /// fixed: none without facts; `x = y` relates `x, y` and `x + 1, y + 1`;
    /// `y = 0` relates `x, x + y`, `y, 0` and `1, y + 1`.
    #[test]
    fn retained_endpoint_equality_preserves_memory_and_arithmetic_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int32_var(Variable(993811));
        let y = int32_var(Variable(993812));
        let zero = int32_literal(0);
        let one = int32_literal(1);
        let p = Address::symbolic(Variable(993813));
        let before = crate::kernel::intern_memory(SymbolicMemory::new());
        let load = read_word(ProgramPoint::at(&before), p, LoadKind::Int32);
        let terms = [
            x.clone(),
            y.clone(),
            zero.clone(),
            one.clone(),
            folded_add(x.clone(), one.clone()),
            folded_add(y.clone(), one),
            folded_add(x.clone(), y.clone()),
            load,
        ];
        let contexts: [(PureFactContext, &[(usize, usize)]); 3] = [
            (PureFactContext::new(), &[]),
            (
                PureFactContext::new()
                    .assume_condition_field(root_condition::int32_equal(x, y.clone()), true),
                &[(0, 1), (4, 5)],
            ),
            (
                PureFactContext::new()
                    .assume_condition_field(root_condition::int32_equal(y, zero), true),
                &[(0, 6), (1, 2), (3, 5)],
            ),
        ];
        for (context, equal_pairs) in contexts {
            let _scope = context.enter_id_scope();
            for (li, left) in terms.iter().enumerate() {
                for (ri, right) in terms.iter().enumerate() {
                    let expected = li == ri || equal_pairs.contains(&(li.min(ri), li.max(ri)));
                    let exports = KernelTermExport::machine_export_count();
                    assert_eq!(
                        int32_operand_values_equal_for_memory_resolution(
                            V::Shared(left),
                            V::Shared(right),
                            &context
                        ),
                        expected,
                        "operands={li},{ri}"
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }
}

#[cfg(test)]
mod retained_run_access_tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, MachineOperandView,
        VerificationSession,
    };

    #[test]
    fn retained_index_constant_walkers_preserve_signed_word_values() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let base = Address::new(
            "retained_index_constants".into(),
            AddressOffset::constant(0),
        );
        for bits in [0, 1, 0x8000_0000, u32::MAX] {
            let literal = crate::kernel::test_terms::int32_literal(bits);
            let zero = crate::kernel::test_terms::int32_literal(0);
            let root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Subtract, [literal, zero]);
            let pointer = base.with_offset(AddressOffset::int32_scaled(
                MachineOperandView::Shared(&root).retain(ty),
                4,
            ));
            let expected = i64::from(bits as i32) * 4;
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                offset_atoms_and_constant(&pointer.offset),
                (Vec::new(), expected)
            );
            assert_eq!(exact_constant_byte_shift(&pointer, &base), Some(expected));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn retained_run_lookup_preserves_pinned_slots_and_holes() {
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let _session = VerificationSession::enter();
            let atom =
                KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1018602));
            let root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [atom.clone(), atom]);
            let index = MachineOperandView::Shared(&root).retain(ty);
            let base = Address::new("retained_run_lookup".into(), AddressOffset::constant(0));
            let run = CellRun::new_with_mode(
                base.clone(),
                4,
                ProgramType::Int32,
                8,
                crate::kernel::intern_memory(SymbolicMemory::new()),
                crate::kernel::primitives::RunValueMode::Constant(
                    crate::kernel::test_terms::int32_literal_value(7),
                ),
                Default::default(),
            );
            let pointer = base.with_offset(if ty == MachineIntegerType::Int32 {
                AddressOffset::int32_scaled(index.clone(), 4)
            } else {
                AddressOffset::int64_scaled(index.clone(), 4, true)
            });
            let literal = crate::kernel::test_terms::machine_literal(ty, 2);
            let equality = crate::kernel::machine_integer::comparison::condition_for_operand_views(
                ty,
                CompareRelation::Equal,
                [index.operand_view(), MachineOperandView::Shared(&literal)],
            );
            let empty = PureFactContext::new();
            let pinned = empty.clone().assume_condition_field(equality, true);
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                run_value_at_equal_displaced_pointer(&run, &pointer, &base.offset, &empty),
                None
            );
            assert_eq!(
                run_value_at_equal_displaced_pointer(&run, &pointer, &base.offset, &pinned),
                Some(crate::kernel::test_terms::int32_literal_value(7))
            );
            let mut holes = run.holes().clone();
            holes.insert(2);
            assert_eq!(
                run_value_at_equal_displaced_pointer(
                    &run.with_holes(holes),
                    &pointer,
                    &base.offset,
                    &pinned
                ),
                None
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[cfg(test)]
mod retained_wide_offset_tests {
    use super::*;
    use crate::kernel::assumptions::{wide_index_binary, wide_index_comparison};
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, VerificationSession,
    };

    #[test]
    fn wide_offset_equality_retains_indices_and_requires_no_wrap() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let root = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1018701));
        let index = MachineOperandView::Shared(&root).retain(ty);
        let advanced = wide_index_binary(
            MachineBinaryOp::Add,
            index.operand_view(),
            MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(1)),
        );
        let scaled = |value| AddressOffset::int64_scaled(value, 8, true);
        let stepped = AddressOffset::raw_add(scaled(index.clone()), AddressOffset::constant(8));
        let whole = scaled(advanced);
        let empty = PureFactContext::new();
        let bounded = empty.clone().assume_condition_field(
            wide_index_comparison(
                CompareRelation::LessEqual,
                index.operand_view(),
                MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(
                    u64::MAX - 1,
                )),
            ),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        for (left, right) in [(&stepped, &whole), (&whole, &stepped)] {
            assert_eq!(
                pointer_offsets_equal_for_memory_resolution(left, right, &bounded),
                Some(true)
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_ne!(
            pointer_offsets_equal_for_memory_resolution(&stepped.clone(), &whole.clone(), &empty),
            Some(true)
        );
        let wraps = empty.assume_condition_field(
            wide_index_comparison(
                CompareRelation::Equal,
                index.operand_view(),
                MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(u64::MAX)),
            ),
            true,
        );
        assert_ne!(
            pointer_offsets_equal_for_memory_resolution(&stepped.clone(), &whole.clone(), &wraps),
            Some(true)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn wide_offset_pinning_keeps_the_high_word_without_export() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let root = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1018702));
        let index = MachineOperandView::Shared(&root).retain(ty);
        let scaled = AddressOffset::int64_scaled(index.clone(), 8, true);
        let big = (1u64 << 40) + 2;
        let facts = PureFactContext::new().assume_condition_field(
            wide_index_comparison(
                CompareRelation::Equal,
                index.operand_view(),
                MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(big)),
            ),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        for (offset, expected) in [
            (big as i64 * 8, true),
            (16, false),
            (-8, false),
            (17, false),
        ] {
            for (left, right) in [
                (&scaled, &AddressOffset::constant(offset)),
                (&AddressOffset::constant(offset), &scaled),
            ] {
                assert_eq!(
                    pointer_offsets_equal_for_memory_resolution(left, right, &facts),
                    Some(expected)
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
#[path = "memory_resolution/retained_index_checks.rs"]
mod retained_index_checks;

#[cfg(test)]
mod operand_equality_view_tests {
    use super::*;
    use crate::kernel::test_terms::view;
    use crate::kernel::{
        KernelTermExport, MachineIntegerType as Ty, StoredConditionTerm, test_terms as roots,
    };

    #[test]
    fn float_arithmetic_resolution_preserves_the_operation_without_export() {
        use crate::kernel::{FloatBinaryOperator, FloatOperandView, KernelFloatType};
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let x = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1045012),
            );
            let zero = format.literal_from_bits(0);
            let add =
                |a, b| KernelTerm::float_binary(format, FloatBinaryOperator::Add, [a, b]).unwrap();
            let sum = add(x.clone(), zero.clone());
            let swapped = add(zero.clone(), x.clone());
            let negative = KernelTerm::float_negate(format, x.clone()).unwrap();
            let exports = KernelTermExport::float_export_count();
            let equal = |a, b| {
                float_values_equal_for_memory_resolution(
                    FloatOperandView::Shared(a),
                    FloatOperandView::Shared(b),
                    &facts,
                )
            };
            assert!(equal(&sum, &sum));
            for (a, b) in [
                (&sum, &swapped),
                (&sum, &zero),
                (&sum, &negative),
                (&negative, &x),
            ] {
                assert!(!equal(a, b));
                assert!(!equal(b, a));
            }
            for root in [&sum, &swapped, &negative] {
                let bits = ResolutionOperand::float_bits(FloatOperandView::Shared(root));
                assert_eq!(bits.view().written_scalar_key(), root.scalar_storage_key());
                assert!(!root.has_cached_machine_leaf());
            }
            assert_eq!(KernelTermExport::float_export_count(), exports);
        }
    }

    #[test]
    fn imported_float_bits_borrow_the_original_call_and_mismatched_read() {
        use crate::kernel::{
            FloatOperandView, KernelFloatType, ProgramPoint, WrittenWordSlot, intern_memory,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1045013));
        let memory = intern_memory(SymbolicMemory::new());
        let read = roots::int32_read(ProgramPoint::at(&memory), cell.clone());
        let facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        for (format, width) in [
            (KernelFloatType::Float32, Ty::Int32),
            (KernelFloatType::Float64, Ty::UInt64),
        ] {
            let make = |word| {
                KernelTerm::opaque_float_call(
                    format,
                    "float_bits".into(),
                    vec![WrittenWordSlot::rewritten_argument(word).unwrap()],
                )
            };
            let first = make(roots::int32_literal(1));
            let second = make(roots::int32_literal(2));
            let unsigned = make(KernelTerm::written_machine_literal(Ty::UInt32, 1));
            let wrong_read = KernelTerm::owned_imported_scalar(
                format.program_type(),
                WrittenWordSlot::rewritten_argument(read.clone()).unwrap(),
            );
            assert_eq!(
                materialized_cell_source(&cell, &format.retain(wrong_read.clone())),
                None
            );
            for root in [&first, &second, &unsigned, &wrong_read] {
                let view = FloatOperandView::Shared(root);
                assert!(
                    matches!(view.scalar_operand(), Err(MachineOperandView::Shared(borrowed)) if borrowed == root)
                );
                let bits = ResolutionOperand::float_bits(view);
                let MachineOperandView::Shared(word) = bits.view();
                assert_eq!(word.ty(), &KernelType::Program(width.program_type()));
                assert_eq!(bits.view().written_scalar_key(), root.scalar_storage_key());
            }
            for other in [&second, &unsigned, &wrong_read] {
                for (a, b) in [(&first, other), (other, &first)] {
                    assert!(!float_values_equal_for_memory_resolution(
                        FloatOperandView::Shared(a),
                        FloatOperandView::Shared(b),
                        &facts,
                    ));
                }
            }
            for root in [&first, &second, &unsigned] {
                assert!(!root.node().written_call_has_native_output());
            }
            let Some(WrittenWordSlot::Read(_, native)) = wrong_read.node().written_word_slot()
            else {
                panic!("read slot")
            };
            assert!(native.get().is_none());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), floats);
    }

    #[test]
    fn resolving_float_control_and_application_words_preserves_their_producers() {
        use crate::kernel::{
            FloatOperandView, KernelFloatType, KernelMatch, KernelTermImport,
            SharedMachineIntegerTerm, WrittenWordSlot,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
        let guard = KernelTerm::variable(KernelType::Bool, Variable(1045014));
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let build = |n| {
                let integer = roots::int32_literal(n);
                let observation =
                    SharedMachineIntegerTerm::from_shared(Ty::Int32, integer.clone()).unwrap();
                let conversion =
                    KernelTerm::float_convert(format, Ty::Int32.program_type(), integer.clone())
                        .unwrap();
                let call = KernelTerm::float_call(
                    format,
                    "choose_float".into(),
                    vec![(integer, Some(observation)), (conversion.clone(), None)],
                );
                let choice = KernelTerm::written_conditional([
                    guard.clone(),
                    call.clone(),
                    format.literal_from_bits(0),
                ])
                .expect("type-preserving conditional");
                let matched = KernelMatch::test_arm(
                    scrutinee.clone(),
                    vec![],
                    Default::default(),
                    choice.clone(),
                )
                .into_term();
                [conversion, call, choice, matched]
            };
            let a = build(21);
            let b = build(22);
            for (x, y) in a.iter().zip(&b) {
                for (left, right) in [(x, y), (y, x)] {
                    let view = FloatOperandView::Shared(left);
                    let bits = ResolutionOperand::float_bits(view);
                    let MachineOperandView::Shared(word) = bits.view();
                    assert!(
                        matches!(word.node().written_word_slot(), Some(WrittenWordSlot::Float(producer)) if producer == left)
                    );
                    assert_eq!(bits.view().written_scalar_key(), view.written_storage_key());
                    assert!(!float_values_equal_for_memory_resolution(
                        view,
                        FloatOperandView::Shared(right),
                        &facts
                    ));
                    assert!(!left.has_cached_machine_leaf());
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), floats);
    }

    #[test]
    fn float_read_resolution_keeps_the_selected_cell_and_width() {
        use crate::kernel::{KernelFloatType, ProgramPoint, intern_memory};
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1045010));
        let alias = Address::symbolic(Variable(1045011));
        let memory = intern_memory(SymbolicMemory::new());
        let facts = PureFactContext::new()
            .assume_condition_field(StoredConditionTerm::address_equal(&cell, &alias), true);
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let point = ProgramPoint::at(&memory).for_exact_read();
            let read =
                |a: &Address| KernelTerm::float_read(format, point.clone(), a.shared().clone());
            let first = read(&cell);
            let other = read(&alias);
            let value = format.retain(first.clone());
            let right = format.retain(other.clone());
            let exports = KernelTermExport::float_export_count();
            assert_eq!(
                materialized_cell_source(&cell, &value),
                Some(memory.clone())
            );
            assert_eq!(materialized_cell_source(&alias, &value), None);
            assert!(!program_values_proven_equal_for_memory_resolution(
                &value,
                &right,
                &PureFactContext::new()
            ));
            assert!(program_values_proven_equal_for_memory_resolution(
                &value, &right, &facts
            ));
            let bits =
                ResolutionOperand::float_bits(crate::kernel::FloatOperandView::Shared(&first));
            assert_eq!(
                bits.view().written_read_parts(),
                Some((&point, &cell, format.load_kind()))
            );
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!first.has_cached_machine_leaf() && !other.has_cached_machine_leaf());
        }
    }

    #[test]
    fn operand_resolution_preserves_read_and_expression_identities() {
        use crate::kernel::execution_value::storage_keys::ScalarAtom;
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("cells".into(), AddressOffset::constant(0));
        let memory = crate::kernel::intern_memory(
            SymbolicMemory::new()
                .with_block("cells", 64)
                .store(cell.clone(), roots::int32_literal_value(7)),
        );
        let read = roots::int32_read(crate::kernel::ProgramPoint::at(&memory), cell);
        let (name, _) = roots::name_integer_read(&read);
        let x = roots::int32_variable(1_045_001);
        let y = roots::int32_variable(1_045_002);
        let promotion = roots::machine_cast(
            Ty::UInt32,
            Ty::Int32,
            roots::uint32_var(Variable(1_045_003)),
        );
        let load = roots::int32_var(name);
        let sum = roots::int32_add(x.clone(), y.clone());
        let swapped = roots::int32_add(y.clone(), x.clone());
        let seven = roots::int32_literal(7);
        let eight = roots::int32_literal(8);
        let roots = [
            &read, &load, &promotion, &sum, &swapped, &x, &seven, &eight, &y,
        ];
        let keys = roots.map(|root| NumericWordKey::of_view(view(root)));
        assert!(matches!(
            keys[0],
            NumericWordKey::Atom(ScalarAtom::Read(_, LoadKind::Int32))
        ));
        assert_eq!(keys[1], NumericWordKey::Atom(ScalarAtom::Variable(name)));
        assert_eq!(
            keys[5],
            NumericWordKey::Atom(ScalarAtom::Variable(Variable(1_045_001)))
        );
        for (i, key) in keys.iter().enumerate() {
            if (2..=4).contains(&i) {
                assert!(matches!(key, NumericWordKey::Compound(_)));
            }
            assert!(
                !keys[..i].contains(key),
                "distinct memo key for operand {i}"
            );
        }

        let equal = |a: &KernelTerm, b: &KernelTerm| {
            PureFactContext::new().assume_condition_field(
                StoredConditionTerm::machine_compare(
                    Ty::Int32,
                    CompareRelation::Equal,
                    [view(a), view(b)],
                ),
                true,
            )
        };
        // Each row assigns an equality class to read, its variable, the
        // promotion, x+y, y+x, x, 7, 8 and y in that order. Unlike the
        // memo keys, the two sums agree by cancellation.
        for (facts, classes) in [
            (PureFactContext::new(), [0, 0, 1, 2, 2, 3, 0, 4, 5]),
            (equal(&x, &seven), [0, 0, 1, 2, 2, 0, 0, 4, 5]),
            (equal(&promotion, &y), [0, 0, 1, 2, 2, 3, 0, 4, 1]),
            (equal(&load, &y), [0, 0, 1, 2, 2, 3, 0, 4, 0]),
        ] {
            for (i, &a) in roots[..6].iter().enumerate() {
                for (j, &b) in roots.iter().enumerate() {
                    let expected = classes[i] == classes[j];
                    let exports = KernelTermExport::machine_export_count();
                    for (left, right) in [(a, b), (b, a)] {
                        assert_eq!(
                            bitvector_operands_proven_equal_for_memory_resolution(
                                view(left),
                                view(right),
                                &facts
                            ),
                            expected,
                            "classes {classes:?}, operands {i} and {j}"
                        );
                    }
                    if i == 2 && j == 2 {
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                    }
                }
            }
        }
    }
}
