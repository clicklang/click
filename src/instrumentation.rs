//! Structured verification events shared by the CLI, profiler, and tests.
//!
//! Verification is synchronous, so a thread-local collector gives each run an
//! independent event stream without global environment mutation.  The legacy
//! `CLICK_TIMINGS` text stream remains available for engine debugging, but
//! normal tooling consumes these values directly.

use std::cell::{Cell, RefCell};
use std::path::PathBuf;
use std::rc::Rc;
use std::time::{Duration, Instant};

#[cfg(any(test, feature = "test-support"))]
#[track_caller]
pub fn assert_constant_work<T: PartialEq + std::fmt::Debug>(samples: &[T]) {
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

/// The tactic name under which the implicit closer proving a simple tactic's
/// open requirement is profiled, at that tactic's site. A bare simple tactic
/// is not a selectable expansion site, so its claim is expanded instead.
pub const IMPLICIT_SOLVE_TACTIC: &str = "implicit closer";
/// The closer at the end of a written loop maintenance phase. Its source
/// index points inside that phase, so expansion can select it by location.
pub const IMPLICIT_LOOP_CLOSER_TACTIC: &str = "implicit loop closer";
/// The tactic name timing records for the implicit tail that ends every
/// script: the C it runs and the goals it closes.
pub const IMPLICIT_TAIL_TACTIC: &str = "implicit tail";

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TacticEvent {
    pub source_tactic_path: Option<Vec<usize>>,
    pub claim: String,
    pub tactic_index: usize,
    pub tactic_name: String,
    pub class: String,
    pub statement_index: usize,
    pub source_index: usize,
}

/// One tactic's deterministic work, as its budget was charged: exclusive of
/// nested tactics, and recorded whether the tactic finished or failed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TacticWorkSample {
    pub tactic: TacticEvent,
    pub work: usize,
    /// Deterministic work between tactic entry and exit, including nested work.
    pub inclusive_work: usize,
    pub failed: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ActiveVerificationWork {
    Tactic(TacticEvent),
    Phase(&'static str),
    Driver,
}

#[derive(Clone, Debug, PartialEq)]
pub enum VerificationEvent {
    Source(PathBuf),
    PhaseStarted(&'static str),
    PhaseFinished {
        name: &'static str,
        elapsed: Duration,
    },
    TacticStarted(TacticEvent),
    TacticFinished {
        tactic: TacticEvent,
        elapsed: Duration,
        work: usize,
    },
    TacticFailed(TacticEvent),
    /// The active loop closer produced written member proofs for its phase.
    LoopCloserProof,
    TacticWorkBudgetExceeded {
        tactic: TacticEvent,
        used: usize,
        limit: usize,
    },
    FunctionFinished {
        name: String,
        elapsed: Duration,
    },
    ContractExecutionFinished {
        function: String,
        elapsed: Duration,
    },
    ContractClaimsFinished {
        function: String,
        elapsed: Duration,
    },
    ClaimPathsPrepared {
        function: String,
        count: usize,
        elapsed: Duration,
    },
    ClaimFinished {
        function: String,
        key: String,
        elapsed: Duration,
    },
    /// Completion of a pure proof claim, including its tactic checking.
    /// Unlike contract certification this is not an additional time bucket.
    ProofClaimFinished {
        function: String,
        claim: String,
        elapsed: Duration,
    },
    /// A nested verifier operation reported for hotspot attribution. These
    /// spans may sit inside tactics or certification and therefore are not
    /// added to the top-level non-overlapping accounting buckets.
    OperationFinished {
        function: String,
        claim: String,
        name: String,
        elapsed: Duration,
        work: usize,
    },
    DeadlineExceeded(ActiveVerificationWork),
    Diagnostic(String),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TacticWorkLimits {
    /// Deterministic work units available to one simple tactic.
    pub simple: usize,
    /// Deterministic work units available to one smart tactic.
    pub smart: usize,
    /// Deterministic work units available to one control tactic,
    /// excluding work performed by its nested tactics.
    pub control: usize,
}

impl Default for TacticWorkLimits {
    /// The deterministic work budget is the only per-tactic bound: no tactic
    /// has a wall-clock limit. It is charged by every unit of recorded
    /// verifier work (`record_deterministic_work`, and the cooperative
    /// checkpoints, which record through the same path), so the same source
    /// spends the same units on any machine under any load, and a scaling
    /// measurement and a budget verdict count the same units.
    ///
    /// Calibration (2026-09-26, base `a8ad65f7`, when the shipped tools'
    /// per-tactic real-time limits were removed and these budgets became the
    /// only per-tactic verdict everywhere; `scripts/measure-tactic-work.sh`,
    /// which runs both fixture harnesses with budgets disabled so no cost is
    /// clipped): the corpus is 36 example sidecars and 2,354 mdtests,
    /// counting every tactic including the gate's generated-certificate
    /// checks.
    ///
    /// - simple: 9,161 tactics, p95 = 1,540, p99 = 4,847, second-largest =
    ///   59,630, max = 73,463 (arena `arena_pipeline` `step`s at
    ///   arena_cells.click:4041 and :3863). 750,000 gives the maximum 10.2x.
    ///   The simple budget is the detector for a pathological simple tactic
    ///   (a slow simple tactic is a Click engine bug), so it stays an order
    ///   of magnitude above the corpus and no higher.
    /// - smart: 12,200 tactics, p95 = 3,162, p99 = 21,899, second-largest =
    ///   957,192, max = 1,069,444 (the `close()` of
    ///   an_unfolded_constant_composite_range_is_one_run_negative.md:29, and
    ///   the arena `have` at arena_cells.click:3846). 2,000,000 gives the
    ///   maximum 1.87x, down from 3.0x at the 2026-09-25 calibration (max
    ///   671,115). The budget is deliberately not raised to regain headroom:
    ///   the arena `have`s grew from 450,033 to 957,192 in one day, and that
    ///   growth is what the budget exists to surface. (It was reduced
    ///   after this calibration: the rewrite chain's closing probe asks only
    ///   the direct logical closer, and premise surface synthesis is lazy
    ///   and charged; `click profile` then puts the heaviest arena `have`
    ///   at 488,691 units, every one counted.) Below them sit the arena `have` at :4290
    ///   (772,427) and loop_frame_rejects_rewritten_field_of_folded_state's
    ///   `close_invariants` (509,163); every other smart tactic is below
    ///   450,000.
    /// - control: 1,850 tactics, p95 = 4,864, p99 = 17,831, second-largest =
    ///   208,965, max = 288,302 (the since-removed negative arena frame fixture's
    ///   `have`, and the arena `have` at :3591). 2,500,000 gives the maximum 8.7x.
    ///
    /// The tactics named above are the corpus's genuinely slow steps, not
    /// headroom to spend. Changing a budget requires a fresh run of the
    /// script over BOTH the examples and the mdtests and a documented
    /// reason; it is never a way to make one proof pass.
    fn default() -> Self {
        Self {
            simple: 750_000,
            smart: 2_000_000,
            control: 2_500_000,
        }
    }
}

impl TacticWorkLimits {
    fn for_class(self, class: &str) -> Option<usize> {
        match class {
            "simple" => Some(self.simple),
            "smart" => Some(self.smart),
            "control" => Some(self.control),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
struct ActiveTactic {
    event: TacticEvent,
    started_at: TacticInstant,
    work_used: usize,
    work_sample_start: Option<(usize, usize)>,
    work_limit: Option<usize>,
    work_exhausted: bool,
    /// Deterministic work by named operation span, populated only while
    /// operation measurement is enabled, so an exhausted budget can report
    /// where its units went instead of only how many there were.
    named_work: std::collections::BTreeMap<String, usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VerificationStop {
    Search,
    Checking,
    RunWork,
    WallClock,
}

impl VerificationStop {
    fn for_tactic(class: &str) -> Self {
        if class == "smart" {
            Self::Search
        } else {
            Self::Checking
        }
    }
}

#[derive(Clone, Debug)]
struct PendingLimit {
    kind: VerificationStop,
    message: String,
}

#[derive(Clone, Copy, Debug)]
struct TacticInstant {
    wall: Instant,
    thread_cpu: Option<Duration>,
}

impl TacticInstant {
    fn now() -> Self {
        Self {
            wall: Instant::now(),
            thread_cpu: thread_cpu_time(),
        }
    }

    fn elapsed(self) -> Duration {
        match (self.thread_cpu, thread_cpu_time()) {
            (Some(start), Some(end)) => end.saturating_sub(start),
            _ => self.wall.elapsed(),
        }
    }

    fn duration_since(self, earlier: Self) -> Duration {
        match (earlier.thread_cpu, self.thread_cpu) {
            (Some(start), Some(end)) => end.saturating_sub(start),
            _ => self.wall.saturating_duration_since(earlier.wall),
        }
    }
}

#[cfg(unix)]
fn thread_cpu_time() -> Option<Duration> {
    let mut value = std::mem::MaybeUninit::<libc::timespec>::uninit();
    // SAFETY: `clock_gettime` initializes the supplied `timespec` on success.
    let result = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, value.as_mut_ptr()) };
    if result != 0 {
        return None;
    }
    // SAFETY: a zero return from `clock_gettime` guarantees initialization.
    let value = unsafe { value.assume_init() };
    let seconds = u64::try_from(value.tv_sec).ok()?;
    let nanoseconds = u32::try_from(value.tv_nsec).ok()?;
    (nanoseconds < 1_000_000_000).then(|| Duration::new(seconds, nanoseconds))
}

#[cfg(not(unix))]
fn thread_cpu_time() -> Option<Duration> {
    None
}

thread_local! {
    static COLLECTORS: RefCell<Vec<Vec<VerificationEvent>>> = const { RefCell::new(Vec::new()) };
    /// Crash-containment bounds: when each expires, and its length for the
    /// message that says which bound stopped the run.
    static DEADLINES: RefCell<Vec<(Instant, Duration)>> = const { RefCell::new(Vec::new()) };
    static DEADLINE_CAPTURED: RefCell<Vec<bool>> = const { RefCell::new(Vec::new()) };
    static TACTIC_WORK_LIMITS: RefCell<Vec<TacticWorkLimits>> = const { RefCell::new(Vec::new()) };
    static ACTIVE_TACTICS: RefCell<Vec<ActiveTactic>> = const { RefCell::new(Vec::new()) };
    static ACTIVE_PHASES: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
    static PENDING_LIMIT: RefCell<Option<PendingLimit>> = const { RefCell::new(None) };
    /// Budget-calibration sinks: each ended tactic's charged work, without
    /// the cost of collecting every verification event.
    static TACTIC_WORK_SINKS: RefCell<Vec<TacticWorkSink>> = const { RefCell::new(Vec::new()) };
    /// Deterministic work consumed by nested measurements. Every unit that
    /// charges a tactic budget also lands here; unlike tactic work, this
    /// includes certification and driver phases outside any tactic, so
    /// scaling tests can measure a complete native verifier transaction
    /// without using wall time.
    static WORK_COUNTERS: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
    /// Whole-run deterministic work budgets ([`with_run_work_limit`]),
    /// charged by the same units as the tactic budgets and the scaling
    /// counters.
    static RUN_WORK_LIMITS: RefCell<Vec<RunWorkLimit>> = const { RefCell::new(Vec::new()) };
    /// A checked variable collector turns each of its deterministic node
    /// charges into a full checkpoint, so it can stop traversing as soon as
    /// any limit fires. The collector itself lives in the kernel reasoning
    /// module; outside this scope a record charges the same budget but does
    /// not interrupt its caller.
    static CHECKED_COLLECTION_DEPTH: Cell<usize> = const { Cell::new(0) };
    static CHECKED_COLLECTION_EXHAUSTED: Cell<bool> = const { Cell::new(false) };
    /// Monotonic count of checked-collector entry attempts. Unlike tactic
    /// work, this remains observable after exhaustion so regressions can
    /// prove that sibling traversal stopped rather than merely becoming
    /// uncharged.
    #[cfg(any(test, feature = "test-support"))]
    static CHECKED_COLLECTION_ATTEMPTS: Cell<usize> = const { Cell::new(0) };
}

/// Makes deterministic work recorded by variable collectors a checkpoint
/// (budget and wall clock) until the guard is dropped. Nested scopes share the
/// outer exhaustion state and do not reset it.
pub(crate) struct CheckedCollectionScope;

impl CheckedCollectionScope {
    pub(crate) fn new() -> Self {
        CHECKED_COLLECTION_DEPTH.with(|depth| {
            if depth.get() == 0 {
                CHECKED_COLLECTION_EXHAUSTED.with(|exhausted| exhausted.set(false));
                #[cfg(any(test, feature = "test-support"))]
                CHECKED_COLLECTION_ATTEMPTS.with(|attempts| attempts.set(0));
            }
            depth.set(depth.get().saturating_add(1));
        });
        Self
    }
}

impl Drop for CheckedCollectionScope {
    fn drop(&mut self) {
        CHECKED_COLLECTION_DEPTH.with(|depth| {
            depth.set(depth.get().saturating_sub(1));
        });
    }
}

pub(crate) fn checked_collection_exhausted() -> bool {
    CHECKED_COLLECTION_DEPTH
        .with(|depth| depth.get() > 0 && CHECKED_COLLECTION_EXHAUSTED.with(Cell::get))
}

#[cfg(test)]
pub(crate) fn checked_collection_attempts() -> usize {
    CHECKED_COLLECTION_ATTEMPTS.with(Cell::get)
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn record_checked_collection_attempt() {
    CHECKED_COLLECTION_DEPTH.with(|depth| {
        if depth.get() > 0 {
            CHECKED_COLLECTION_ATTEMPTS.with(|attempts| {
                attempts.set(attempts.get().saturating_add(1));
            });
        }
    });
}

struct DeadlineGuard;

impl Drop for DeadlineGuard {
    fn drop(&mut self) {
        DEADLINES.with(|deadlines| {
            deadlines.borrow_mut().pop();
        });
        DEADLINE_CAPTURED.with(|captured| {
            captured.borrow_mut().pop();
        });
    }
}

/// Runs an operation under a cooperative wall-clock crash-containment bound.
/// Kernel execution consults it at expression, statement, call, loop, and
/// path checkpoints; verifier phase boundaries consult it as well.
///
/// This bound only stops a hung or CPU-starved run. It is never a verdict
/// about a proof: verdicts come from the deterministic work budgets
/// ([`TacticWorkLimits`], [`with_run_work_limit`]), which count the same
/// units on any machine under any load, and the message of an expired bound
/// says so. The command-line tools install it through
/// `click::cli::with_run_limits`.
pub fn with_deadline<R>(limit: Duration, operation: impl FnOnce() -> R) -> R {
    DEADLINES.with(|deadlines| deadlines.borrow_mut().push((Instant::now() + limit, limit)));
    DEADLINE_CAPTURED.with(|captured| captured.borrow_mut().push(false));
    let _guard = DeadlineGuard;
    operation()
}

struct TacticWorkLimitGuard;

impl Drop for TacticWorkLimitGuard {
    fn drop(&mut self) {
        TACTIC_WORK_LIMITS.with(|limits| {
            limits.borrow_mut().pop();
        });
        PENDING_LIMIT.with(|pending| *pending.borrow_mut() = None);
    }
}

fn tactic_limit_guidance(class: &str) -> &'static str {
    match class {
        "smart" => {
            "; smart search is heuristic, so try a smaller smart tactic or explicit simple tactics"
        }
        "simple" => "; a slow simple tactic is a Click engine bug",
        "control" => "; a slow control tactic is a Click engine bug",
        _ => "",
    }
}

pub fn with_tactic_work_limits<R>(limits: TacticWorkLimits, operation: impl FnOnce() -> R) -> R {
    TACTIC_WORK_LIMITS.with(|installed| installed.borrow_mut().push(limits));
    let _guard = TacticWorkLimitGuard;
    operation()
}

/// Installs the default per-class tactic work budgets unless the caller
/// installed its own. These budgets, and the whole-run budget of
/// [`with_run_work_limit`], are the only limits that decide a verdict; no
/// tactic has a wall-clock limit, so machine load cannot change one.
pub fn with_default_tactic_limits<R>(operation: impl FnOnce() -> R) -> R {
    if std::env::var_os("CLICK_DISABLE_TACTIC_BUDGETS").is_some() {
        return operation();
    }
    if TACTIC_WORK_LIMITS.with(|limits| limits.borrow().is_empty()) {
        with_tactic_work_limits(TacticWorkLimits::default(), operation)
    } else {
        operation()
    }
}

#[derive(Debug)]
struct RunWorkLimit {
    used: usize,
    limit: usize,
    /// The phase of a multi-phase command this budget belongs to, named in
    /// its exhaustion message; `None` for a whole-run budget.
    phase: Option<&'static str>,
    stop_context: Option<String>,
}

struct RunWorkLimitGuard;

impl Drop for RunWorkLimitGuard {
    fn drop(&mut self) {
        RUN_WORK_LIMITS.with(|limits| limits.borrow_mut().pop());
    }
}

/// Runs `operation` under a deterministic whole-run work budget of `limit`
/// units: every unit recorded inside it, whether inside a tactic or in a
/// driver, certification, or lowering phase outside any tactic, charges the
/// budget, and the first checkpoint after it is exhausted fails the run with
/// a message naming the budget and what was running. The same source spends
/// the same units on any machine under any load, so this verdict, unlike the
/// crash-containment bound of [`with_deadline`], cannot change with load.
pub fn with_run_work_limit<R>(limit: usize, operation: impl FnOnce() -> R) -> R {
    push_run_work_limit(limit, None, operation)
}

/// Runs `operation` under its own deterministic work budget of `limit`
/// units, as [`with_run_work_limit`] does for a whole run, for one phase of a
/// command whose phases are budgeted separately (`click expand` generates a
/// certificate, then checks it). The exhaustion message names `phase`.
pub fn with_phase_work_limit<R>(
    phase: &'static str,
    limit: usize,
    operation: impl FnOnce() -> R,
) -> R {
    push_run_work_limit(limit, Some(phase), operation)
}

fn push_run_work_limit<R>(
    limit: usize,
    phase: Option<&'static str>,
    operation: impl FnOnce() -> R,
) -> R {
    RUN_WORK_LIMITS.with(|limits| {
        limits.borrow_mut().push(RunWorkLimit {
            used: 0,
            limit,
            phase,
            stop_context: None,
        })
    });
    let _guard = RunWorkLimitGuard;
    operation()
}

/// The work spent so far under the innermost [`with_run_work_limit`], if
/// any.
pub fn run_work_used() -> Option<usize> {
    RUN_WORK_LIMITS.with(|limits| limits.borrow().last().map(|limit| limit.used))
}

/// The innermost [`with_run_work_limit`]'s units used and limit, if that
/// budget is exhausted.
pub fn run_work_exhaustion() -> Option<(usize, usize)> {
    RUN_WORK_LIMITS.with(|limits| {
        limits
            .borrow()
            .last()
            .filter(|limit| limit.stop_context.is_some())
            .map(|limit| (limit.used, limit.limit))
    })
}

/// What is running now, for a limit's message.
fn active_work_description() -> String {
    ACTIVE_TACTICS
        .with(|active| {
            active.borrow().last().map(|active| {
                format!(
                    "tactic `{}` in `{}`",
                    active.event.tactic_name, active.event.claim
                )
            })
        })
        .or_else(active_phase_description)
        .unwrap_or_else(|| "verification driver".to_string())
}

/// The open phases, outermost first, as a limit's message names them:
/// `frontend > program-entry storage phase` says both what the run was
/// doing and which part of it.
fn active_phase_description() -> Option<String> {
    ACTIVE_PHASES.with(|active| {
        let active = active.borrow();
        (!active.is_empty()).then(|| format!("{} phase", active.join(" > ")))
    })
}

/// Charges `units` to every whole-run budget. Returns `false` when one is
/// exhausted and saves the location where each budget first stopped.
fn charge_run_work(units: usize) -> bool {
    RUN_WORK_LIMITS.with(|limits| {
        let mut limits = limits.borrow_mut();
        let mut can_continue = true;
        for budget in limits.iter_mut() {
            budget.used = budget.used.saturating_add(units);
            if budget.used > budget.limit {
                can_continue = false;
                note_run_work_exhausted(budget);
            }
        }
        can_continue
    })
}

/// Kept out of line so that [`charge_run_work`], which runs on every charge,
/// stays small enough to inline.
#[cold]
#[inline(never)]
fn note_run_work_exhausted(budget: &mut RunWorkLimit) {
    budget.stop_context.get_or_insert_with(|| {
        let owner = match budget.phase {
            Some(phase) => format!("the {phase} phase exhausted its deterministic"),
            None => "the run exhausted its deterministic whole-run".to_string(),
        };
        format!(
            "{owner} work budget after {} units ({} limit) while running {}. Use `click profile` to see where the run spent its work.",
            budget.used, budget.limit, active_work_description(),
        )
    });
}

pub fn exhausted_run_work_context() -> Option<String> {
    RUN_WORK_LIMITS.with(|limits| {
        limits
            .borrow()
            .iter()
            .find_map(|budget| budget.stop_context.clone())
    })
}

thread_local! {
    static UNCHARGED_WORK: Cell<bool> = const { Cell::new(false) };
}

/// Runs `operation` charging none of the deterministic work it records:
/// for a shortcut that replaces a walk which charged nothing, so taking it
/// leaves every budget's charges as they were.
pub fn without_charging<R>(operation: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            UNCHARGED_WORK.with(|flag| flag.set(self.0));
        }
    }
    let _restore = Restore(UNCHARGED_WORK.with(|flag| flag.replace(true)));
    operation()
}

/// An observation outside the work budget must not prime a memo or spend
/// another operation's first-use charge.
#[inline]
pub(crate) fn charging_work() -> bool {
    #[cfg(debug_assertions)]
    if UNCHARGED_DEBUG_CHECK.with(Cell::get) {
        return false;
    }
    !UNCHARGED_WORK.with(Cell::get)
}

/// Setup work can be replayed as a single charge only outside a tactic,
/// with normal accounting and the default numeric-operation allowance.
/// An uncharged observation must never seed a later budgeted check.
pub fn can_reuse_setup_work() -> bool {
    charging_work()
        && ACTIVE_TACTICS.with(|active| active.borrow().is_empty())
        && TACTIC_WORK_LIMITS.with(|limits| limits.borrow().is_empty())
}

/// Records `units` of deterministic verifier work.
///
/// This is the common accounting path for deterministic work, whether it
/// arrives here or through a cooperative checkpoint
/// ([`deadline_exceeded`], [`deadline_exceeded_with_work`]). Recording does
/// not interrupt the caller: an exhausted budget becomes a pending limit
/// that the next checkpoint reports, and the verifier checks for one after
/// every function, so no tactic can finish green past its budget. A
/// checkpoint additionally consults the wall-clock deadlines.
///
/// Inside a [`CheckedCollectionScope`] each record is itself a checkpoint,
/// and once one reports exhaustion the rest of the scope stops charging so
/// the collector can unwind.
pub fn record_deterministic_work(units: usize) {
    if !charging_work() {
        return;
    }
    if CHECKED_COLLECTION_DEPTH.with(|depth| depth.get() > 0) {
        if CHECKED_COLLECTION_EXHAUSTED.with(Cell::get) {
            return;
        }
        // A decision's spent fuel stops the decision, not a collection that
        // encloses it: the collection's exhaustion outlives the decision.
        if deadline_exceeded_with_work(units) && !decision_fuel_exhausted() {
            CHECKED_COLLECTION_EXHAUSTED.with(|flag| flag.set(true));
        }
        return;
    }
    charge_deterministic_work(units);
}

#[cfg(debug_assertions)]
thread_local! {
    static UNCHARGED_DEBUG_CHECK: Cell<bool> = const { Cell::new(false) };
}

/// Runs a debug-build self-check without charging its work: the check
/// recomputes an answer the release build takes on trust, so charging it
/// would make a debug run's deterministic work and budgets differ from the
/// release run's.
///
/// Not charging is not enough on its own: a check that names a value or
/// fills a memo the checked code reads later leaves that later read cheaper
/// in a debug build than in a release one. The test-only `without_debug_checks`
/// runs an operation with every check skipped, as a release build runs it, so a
/// test can compare the two.
#[cfg(debug_assertions)]
pub fn uncharged_debug_check(check: impl FnOnce()) {
    if DEBUG_CHECKS_SKIPPED.with(Cell::get) {
        return;
    }
    let previous = UNCHARGED_DEBUG_CHECK.with(|flag| flag.replace(true));
    check();
    UNCHARGED_DEBUG_CHECK.with(|flag| flag.set(previous));
}

/// Opt-in debug-build cross-check for the separation corpus runs. It never
/// changes production candidate selection or contributes proof authority.
#[cfg(debug_assertions)]
pub(crate) fn separation_candidate_cross_checks_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("CLICK_DEBUG_CHECK_SEPARATION_CANDIDATES").is_some())
}

/// The records file of one lowering audit (`click audit fact-stability`,
/// `click audit raise-lower`). It starts as the file its environment
/// variable names, and `click audit` points it at a file, or at none, for
/// each audit it runs in turn. The audits are uncharged and never decide.
pub struct AuditRecords {
    variable: &'static str,
    file: std::sync::OnceLock<std::sync::Mutex<Option<std::fs::File>>>,
    on: std::sync::atomic::AtomicBool,
    checked: std::sync::atomic::AtomicUsize,
}

impl AuditRecords {
    const fn new(variable: &'static str) -> Self {
        Self {
            variable,
            file: std::sync::OnceLock::new(),
            on: std::sync::atomic::AtomicBool::new(false),
            checked: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    fn open(path: &std::path::Path) -> std::io::Result<std::fs::File> {
        std::fs::File::options()
            .create(true)
            .append(true)
            .open(path)
    }

    fn slot(&self) -> &std::sync::Mutex<Option<std::fs::File>> {
        self.file.get_or_init(|| {
            let file = std::env::var_os(self.variable)
                .and_then(|path| Self::open(std::path::Path::new(&path)).ok());
            self.on
                .store(file.is_some(), std::sync::atomic::Ordering::Relaxed);
            std::sync::Mutex::new(file)
        })
    }

    /// Whether this audit is recording.
    pub fn enabled(&self) -> bool {
        self.slot();
        self.on.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Appends one record.
    pub fn write(&self, line: &str) {
        use std::io::Write as _;
        if let Ok(mut file) = self.slot().lock()
            && let Some(file) = file.as_mut()
        {
            let _ = file.write_all(line.as_bytes());
        }
    }

    /// Counts one fact, lowering or step the audit checked, recorded or not.
    pub fn count_checked(&self) {
        self.checked
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    fn redirect(&self, path: Option<&std::path::Path>) -> std::io::Result<()> {
        let file = path.map(Self::open).transpose()?;
        let mut slot = self
            .slot()
            .lock()
            .map_err(|_| std::io::Error::other("audit records lock poisoned"))?;
        self.on
            .store(file.is_some(), std::sync::atomic::Ordering::Relaxed);
        self.checked.store(0, std::sync::atomic::Ordering::Relaxed);
        *slot = file;
        Ok(())
    }
}

/// The fact-stability audit's records: `CLICK_FACT_STABILITY`, which the
/// kernel's fact-stability check (`kernel::fact_stability`) appends to. The
/// variable is read here, outside the kernel.
pub(crate) static FACT_STABILITY_RECORDS: AuditRecords = AuditRecords::new("CLICK_FACT_STABILITY");

/// The raise-lower audit's records: `CLICK_RAISE_LOWER`.
pub static RAISE_LOWER_RECORDS: AuditRecords = AuditRecords::new("CLICK_RAISE_LOWER");

/// A lowering audit `click audit` can run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoweringAudit {
    FactStability,
    RaiseLower,
}

impl LoweringAudit {
    fn records(self) -> &'static AuditRecords {
        match self {
            LoweringAudit::FactStability => &FACT_STABILITY_RECORDS,
            LoweringAudit::RaiseLower => &RAISE_LOWER_RECORDS,
        }
    }

    /// Records this audit to `path` from now on, or stops recording it, and
    /// restarts its count of checked items.
    pub fn record_to(self, path: Option<&std::path::Path>) -> std::io::Result<()> {
        self.records().redirect(path)
    }

    /// How many lowerings (fact stability) or facts and goals (raise-lower)
    /// the audit checked since it was last pointed at a file.
    pub fn checked(self) -> usize {
        self.records()
            .checked
            .load(std::sync::atomic::Ordering::Relaxed)
    }
}

/// The file `CLICK_FORMAT_AUDIT` names, which the kernel's signedness audit
/// (`kernel::machine_integer::format_audit`) appends to. The variable is read
/// here, outside the kernel; the audit is uncharged and never decides.
pub(crate) fn format_audit_sink() -> Option<&'static std::sync::Mutex<std::fs::File>> {
    static SINK: std::sync::OnceLock<Option<std::sync::Mutex<std::fs::File>>> =
        std::sync::OnceLock::new();
    SINK.get_or_init(|| {
        let path = std::env::var_os("CLICK_FORMAT_AUDIT")?;
        std::fs::File::options()
            .create(true)
            .append(true)
            .open(path)
            .ok()
            .map(std::sync::Mutex::new)
    })
    .as_ref()
}

/// The claim and tactic the running thread is checking, for a census line:
/// the innermost active tactic's, or two empty strings outside any tactic.
pub(crate) fn active_claim_and_tactic() -> (String, String) {
    ACTIVE_TACTICS.with(|active| {
        active.borrow().last().map_or_else(
            || (String::new(), String::new()),
            |tactic| (tactic.event.claim.clone(), tactic.event.tactic_name.clone()),
        )
    })
}

/// Opt-in debug-build cross-check: `CLICK_DEBUG_CHECK_LAZY_RESERVATIONS=1`
/// collects every lazy reservation a kernel execution bound answered and
/// checks the bound's answer against it, for corpus validation. The flag is
/// read here, outside the kernel; the check is uncharged and never decides.
#[cfg(debug_assertions)]
pub(crate) fn lazy_reservation_cross_checks_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var_os("CLICK_DEBUG_CHECK_LAZY_RESERVATIONS").is_some_and(|value| value == "1")
    })
}

/// Whether the caller runs inside an [`uncharged_debug_check`]. A rule that
/// collects side results from a predicate the check re-invokes skips them
/// there, so a debug build collects exactly what a release build does.
pub(crate) fn in_uncharged_debug_check() -> bool {
    #[cfg(debug_assertions)]
    {
        UNCHARGED_DEBUG_CHECK.with(Cell::get)
    }
    #[cfg(not(debug_assertions))]
    {
        false
    }
}

/// Speculative presentation searches belong to a smart proof producer, not
/// to explicit certificate validation or proof finalization.
pub fn smart_tactic_active() -> bool {
    ACTIVE_TACTICS.with(|active| {
        active
            .borrow()
            .last()
            .is_some_and(|tactic| tactic.event.class == "smart")
    })
}

#[cfg(debug_assertions)]
thread_local! {
    static DEBUG_CHECKS_SKIPPED: Cell<bool> = const { Cell::new(false) };
}

/// Runs `operation` with every [`uncharged_debug_check`] skipped, so a
/// debug build does exactly what a release build does. A release build has
/// no such checks, and this is `operation` itself.
#[cfg(any(test, feature = "test-support"))]
pub fn without_debug_checks<R>(operation: impl FnOnce() -> R) -> R {
    #[cfg(debug_assertions)]
    {
        let previous = DEBUG_CHECKS_SKIPPED.with(|flag| flag.replace(true));
        let result = operation();
        DEBUG_CHECKS_SKIPPED.with(|flag| flag.set(previous));
        result
    }
    #[cfg(not(debug_assertions))]
    operation()
}

thread_local! {
    static REPLAY_DISCOVERY: RefCell<Option<ReplayDiscovery>> = const { RefCell::new(None) };
}

pub type ReplayDiscovery = Rc<RefCell<Option<String>>>;

pub struct ReplayDiscoveryScope(Option<ReplayDiscovery>);

impl ReplayDiscoveryScope {
    pub fn enter(discovery: &ReplayDiscovery) -> Self {
        Self(REPLAY_DISCOVERY.with(|active| active.borrow_mut().replace(Rc::clone(discovery))))
    }
}

impl Drop for ReplayDiscoveryScope {
    fn drop(&mut self) {
        REPLAY_DISCOVERY.with(|active| *active.borrow_mut() = self.0.take());
    }
}

/// Records the first attempt to use discovery during a selected claim's
/// explicit replay. Search entry points that can refuse use the return value.
pub fn replay_forbids_discovery(operation: &'static str) -> bool {
    if in_uncharged_debug_check() {
        return false;
    }
    REPLAY_DISCOVERY.with(|active| {
        let active = active.borrow();
        let Some(discovery) = active.as_ref() else {
            return false;
        };
        let mut first = discovery.borrow_mut();
        if first.is_none() {
            let site = ACTIVE_TACTICS.with(|tactics| {
                tactics.borrow().last().map_or_else(String::new, |active| {
                    let tactic = &active.event;
                    format!(
                        " in `{}` at tactic {} (`{}`)",
                        tactic.claim, tactic.source_index, tactic.tactic_name,
                    )
                })
            });
            *first = Some(format!("entered discovery `{operation}`{site}"));
        }
        true
    })
}

/// A checked operation's own allowance, independent of any enclosing search.
/// `input_units` counts the explicitly selected entries the operation processes;
/// callers must not derive it from ambient context size. Nested scopes share
/// charges for containment, while tactic/profile work is still recorded once.
pub struct CheckingWorkScope;
struct CheckingWorkFrame {
    name: &'static str,
    used: usize,
    limit: usize,
}
thread_local! {
    static CHECKING_WORK: RefCell<Vec<CheckingWorkFrame>> = const { RefCell::new(Vec::new()) };
}
impl CheckingWorkScope {
    pub fn new(name: &'static str, input_units: usize) -> Self {
        let limit = TACTIC_WORK_LIMITS.with(|limits| {
            limits.borrow().last().map_or(usize::MAX, |limits| {
                limits.simple.saturating_mul(input_units.max(1))
            })
        });
        CHECKING_WORK.with(|frames| {
            frames.borrow_mut().push(CheckingWorkFrame {
                name,
                used: 0,
                limit,
            })
        });
        Self
    }
}
impl Drop for CheckingWorkScope {
    fn drop(&mut self) {
        CHECKING_WORK.with(|frames| {
            frames.borrow_mut().pop().expect("checking scope");
        });
    }
}
fn charge_checking_work(units: usize) -> bool {
    let exhausted = CHECKING_WORK.with(|frames| {
        let mut frames = frames.borrow_mut();
        for frame in frames.iter_mut() {
            frame.used = frame.used.saturating_add(units);
        }
        frames
            .iter()
            .rev()
            .find(|frame| frame.used > frame.limit)
            .map(|frame| (frame.name, frame.used, frame.limit))
    });
    let Some((name, used, limit)) = exhausted else {
        return true;
    };
    PENDING_LIMIT.with(|pending| {
        let mut pending = pending.borrow_mut();
        if pending.is_none() {
            let site = ACTIVE_TACTICS.with(|active| active.borrow().last().map(|current| {
                let tactic = &current.event;
                format!(" inside tactic `{}` in `{}` (statement {}, source tactic {})",
                    tactic.tactic_name, tactic.claim, tactic.statement_index, tactic.source_index)
            })).unwrap_or_else(|| " outside a written tactic".into());
            *pending = Some(PendingLimit {
                kind: VerificationStop::Checking,
                message: format!("checking operation `{name}` exhausted its deterministic work allowance after {used} units ({limit} limit){site}; expensive checking is a Click engine performance defect"),
            });
        }
    });
    false
}

/// Charges `units` to every scaling counter and whole-run budget. The
/// innermost active tactic also pays for work within its allowance.
/// Returns `false` when a budget is exhausted.
fn charge_deterministic_work(units: usize) -> bool {
    spend_decision_fuel(units);
    WORK_COUNTERS.with(|counters| {
        for counter in counters.borrow_mut().iter_mut() {
            *counter = counter.saturating_add(units);
        }
    });
    let checking = charge_checking_work(units);
    let tactic = charge_tactic_work(units);
    let run = charge_run_work(units);
    checking && tactic && run
}

/// Charges `units` to the innermost active tactic's budget. Returns `false`
/// when that budget is exhausted; the first exhaustion leaves a pending work
/// limit whose message names the tactic, its units, and where they went,
/// and emits one [`VerificationEvent::TacticWorkBudgetExceeded`].
fn charge_tactic_work(units: usize) -> bool {
    let within = ACTIVE_TACTICS.with(|active| {
        let mut active = active.borrow_mut();
        let Some(current) = active.last_mut() else {
            return true;
        };
        if current.work_exhausted {
            return false;
        }
        current.work_used = current.work_used.saturating_add(units);
        current
            .work_limit
            .is_none_or(|limit| current.work_used <= limit)
    });
    within || tactic_work_remains()
}

/// What [`charge_tactic_work`] answers once the innermost tactic is past its
/// limit, reporting that the first time. Kept out of line so that the charge
/// itself, which runs on every record, stays small enough to inline.
#[cold]
#[inline(never)]
fn tactic_work_remains() -> bool {
    let exhausted = ACTIVE_TACTICS.with(|active| {
        let mut active = active.borrow_mut();
        let current = active.last_mut()?;
        if current.work_exhausted {
            // Already reported: stay exhausted without rebuilding the
            // message on every later record, unless the pending limit was
            // cleared underneath the still-running tactic.
            if PENDING_LIMIT.with(|pending| pending.borrow().is_some()) {
                return Some(None);
            }
            return Some(Some((
                current.event.clone(),
                current.work_used,
                current.work_limit?,
                current.named_work.clone(),
            )));
        }
        let limit = current.work_limit?;
        current.work_exhausted = true;
        Some(Some((
            current.event.clone(),
            current.work_used,
            limit,
            current.named_work.clone(),
        )))
    });
    let Some(exhausted) = exhausted else {
        return true;
    };
    let Some((tactic, used, limit, named_work)) = exhausted else {
        return false;
    };
    let first = PENDING_LIMIT.with(|pending| {
        let mut pending = pending.borrow_mut();
        if pending.is_some() {
            false
        } else {
            *pending = Some(PendingLimit {
                kind: VerificationStop::for_tactic(&tactic.class),
                message: format!(
                    "tactic `{}` in `{}` exhausted its deterministic {} work budget after {used} units ({limit} limit; statement {}, source tactic {})",
                    tactic.tactic_name,
                    tactic.claim,
                    tactic.class,
                    tactic.statement_index,
                    tactic.source_index,
                ) + &work_attribution_summary(&named_work, used)
                    + tactic_limit_guidance(&tactic.class),
            });
            true
        }
    });
    if first {
        emit(VerificationEvent::TacticWorkBudgetExceeded {
            tactic,
            used,
            limit,
        });
    }
    false
}

/// The top named-operation work consumers for an exhausted budget, or a
/// pointer at how to collect them. Attribution exists only while operation
/// measurement is enabled, so the unmeasured case says how to rerun rather
/// than implying the units are untraceable. Spans still open when the budget
/// dies report their work so far, since their completed attribution does not
/// exist yet.
fn work_attribution_summary(
    named_work: &std::collections::BTreeMap<String, usize>,
    work_used: usize,
) -> String {
    let open = OPEN_OPERATION_SPANS.with(|spans| {
        spans
            .borrow()
            .iter()
            .map(|(name, entry_work)| {
                format!(
                    "`{name}` ({} units in)",
                    work_used.saturating_sub(*entry_work)
                )
            })
            .collect::<Vec<_>>()
    });
    if named_work.is_empty() && open.is_empty() {
        return "\n  named-operation attribution was not collected; rerun under `click profile` or with CLICK_TIMINGS=1 to see where the units went".to_string();
    }
    let mut summary = String::new();
    if !open.is_empty() {
        summary.push_str(&format!("\n  open operation spans: {}", open.join(" > ")));
    }
    if !named_work.is_empty() {
        let mut spans = named_work.iter().collect::<Vec<_>>();
        spans.sort_by(|left, right| right.1.cmp(left.1).then_with(|| left.0.cmp(right.0)));
        let listed = spans
            .iter()
            .take(5)
            .map(|(name, work)| format!("{work} `{name}`"))
            .collect::<Vec<_>>()
            .join(", ");
        summary.push_str(&format!("\n  top completed operation work: {listed}"));
    }
    summary
}

/// Runs one native verifier operation and returns the cooperative work it
/// consumed, including work outside tactic scopes. Measurements nest: an
/// inner counter also contributes to every enclosing counter.
///
/// This is intended for deterministic scaling regressions. It counts exactly
/// the units the tactic budgets are charged, so a scaling measurement and a
/// budget verdict cannot disagree about a step's cost. It deliberately does
/// not pretend that uninstrumented allocation or copying is free; hot
/// representations must record their traversal work so both see it.
struct WorkCounterGuard {
    active: bool,
}

impl WorkCounterGuard {
    fn enter() -> Self {
        WORK_COUNTERS.with(|counters| counters.borrow_mut().push(0));
        Self { active: true }
    }

    fn finish(mut self) -> usize {
        self.active = false;
        WORK_COUNTERS.with(|counters| {
            counters
                .borrow_mut()
                .pop()
                .expect("deterministic work counter should remain installed")
        })
    }
}

impl Drop for WorkCounterGuard {
    fn drop(&mut self) {
        if self.active {
            WORK_COUNTERS.with(|counters| {
                counters.borrow_mut().pop();
            });
        }
    }
}

thread_local! {
    /// The units the open outermost condition decision may still spend, or
    /// `None` outside one.
    static DECISION_FUEL: Cell<Option<usize>> = const { Cell::new(None) };
    /// The most units one outermost decision on this thread has spent.
    static DECISION_FUEL_PEAK: Cell<usize> = const { Cell::new(0) };
}

/// The units one outermost condition decision may spend
/// ([`with_decision_fuel`]). The costliest decision in the gate spent
/// 137,792 units (2026-10-20), so this leaves about seventy times that for
/// larger examples, and still bounds a perverse fact set.
pub(crate) const DECISION_FUEL_LIMIT: usize = 10_000_000;

/// Runs one kernel condition decision under a per-query fuel of `limit`
/// units.
///
/// The decision is checking that simple tactics rely on, so it must be
/// bounded by construction, not only by the enclosing tactic or run budget:
/// a simple step has no tactic budget of its own. Every unit charged inside
/// the decision, and every unit of [`spend_decision_fuel`], spends fuel.
/// Once it is spent every checkpoint inside reports an interruption, so the
/// decision ends undecided, and the interruption is noted as incomplete
/// reasoning, so no memo keeps the undecided answer. Running out of fuel is
/// not a verification limit: it leaves no pending limit and fails nothing on
/// its own. A decision nested in an open one shares that one's fuel.
pub(crate) fn with_decision_fuel<R>(limit: usize, operation: impl FnOnce() -> R) -> R {
    if DECISION_FUEL.with(Cell::get).is_some() {
        return operation();
    }
    struct Close(usize);
    impl Drop for Close {
        fn drop(&mut self) {
            let remaining = DECISION_FUEL.with(|fuel| fuel.take()).unwrap_or(0);
            let spent = self.0.saturating_sub(remaining);
            DECISION_FUEL_PEAK.with(|peak| peak.set(peak.get().max(spent)));
        }
    }
    DECISION_FUEL.with(|fuel| fuel.set(Some(limit)));
    let _close = Close(limit);
    operation()
}

/// Spends `units` of the open decision's fuel, charging no budget: for a
/// walk inside a decision whose steps charge nothing, so the fuel bounds it
/// without changing what any budget is charged.
pub(crate) fn spend_decision_fuel(units: usize) {
    DECISION_FUEL.with(|fuel| {
        if let Some(remaining) = fuel.get() {
            fuel.set(Some(remaining.saturating_sub(units)));
        }
    });
}

/// Whether the open decision has spent its fuel.
pub(crate) fn decision_fuel_exhausted() -> bool {
    DECISION_FUEL.with(Cell::get) == Some(0)
}

/// The most fuel one outermost decision on this thread has spent, then
/// resets it.
pub fn take_decision_fuel_peak() -> usize {
    DECISION_FUEL_PEAK.with(|peak| peak.replace(0))
}

/// What one entry of a memo that outlives a function's verification cost to
/// compute: its own work, and the entries its computation consulted. A
/// function pays for an entry as a fresh process verifying it alone would:
/// the first use of an entry in a function's verification charges the entry
/// and every dependency not yet used in that verification, and later uses in
/// the same verification are free. Earlier functions' work therefore never
/// changes a later function's work, while their entries still save time.
pub(crate) struct MemoCharge {
    own: usize,
    generation: Cell<u64>,
    dependencies: Vec<Rc<MemoCharge>>,
}

/// An entry's computation that is still running, collecting what it
/// consults.
#[derive(Default)]
struct OpenMemoComputation {
    dependencies: Vec<Rc<MemoCharge>>,
    /// Work charged inside this computation for the entries it consulted,
    /// which their own charges account for.
    consulted: usize,
}

thread_local! {
    static MEMO_GENERATION: Cell<u64> = const { Cell::new(0) };
    static OPEN_MEMO_COMPUTATIONS: RefCell<Vec<OpenMemoComputation>> = const { RefCell::new(Vec::new()) };
}

/// Starts charging memo entries afresh, at the start of each function's
/// verification.
pub(crate) fn advance_memo_generation() {
    MEMO_GENERATION.with(|generation| generation.set(generation.get().wrapping_add(1)));
}

impl MemoCharge {
    /// Computes a new entry with `compute`, recording its own work and the
    /// entries it consults, beside the `consulted` entries the caller
    /// already used to build it.
    pub(crate) fn compute<T>(
        consulted: impl IntoIterator<Item = Rc<MemoCharge>>,
        compute: impl FnOnce() -> T,
    ) -> (T, Rc<MemoCharge>) {
        OPEN_MEMO_COMPUTATIONS.with(|open| open.borrow_mut().push(Default::default()));
        let (value, work) = measure_deterministic_work(compute);
        let open = OPEN_MEMO_COMPUTATIONS
            .with(|open| open.borrow_mut().pop())
            .expect("open memo computation");
        let mut dependencies = open.dependencies;
        dependencies.extend(consulted);
        let charge = Rc::new(MemoCharge {
            own: work.saturating_sub(open.consulted),
            generation: Cell::new(MEMO_GENERATION.with(Cell::get)),
            dependencies,
        });
        OPEN_MEMO_COMPUTATIONS.with(|open| {
            if let Some(parent) = open.borrow_mut().last_mut() {
                parent.dependencies.push(charge.clone());
                parent.consulted += work;
            }
        });
        (value, charge)
    }

    /// Uses an existing entry: the first use in a function's verification
    /// charges it and its dependencies not yet used in that verification.
    pub(crate) fn hit(charge: &Rc<MemoCharge>) {
        let generation = MEMO_GENERATION.with(Cell::get);
        let mut charged = 0usize;
        let mut pending = vec![charge.clone()];
        while let Some(entry) = pending.pop() {
            if entry.generation.get() == generation {
                continue;
            }
            entry.generation.set(generation);
            charged = charged.saturating_add(entry.own);
            pending.extend(entry.dependencies.iter().cloned());
        }
        if charged > 0 {
            record_deterministic_work(charged);
        }
        OPEN_MEMO_COMPUTATIONS.with(|open| {
            if let Some(parent) = open.borrow_mut().last_mut() {
                parent.dependencies.push(charge.clone());
                parent.consulted += charged;
            }
        });
    }
}

impl Drop for MemoCharge {
    // Dependency chains are as deep as the terms they key; release them
    // without recursion.
    fn drop(&mut self) {
        let mut pending = std::mem::take(&mut self.dependencies);
        while let Some(entry) = pending.pop() {
            if let Ok(mut entry) = Rc::try_unwrap(entry) {
                pending.append(&mut entry.dependencies);
            }
        }
    }
}

pub fn measure_deterministic_work<R>(operation: impl FnOnce() -> R) -> (R, usize) {
    let counter = WorkCounterGuard::enter();
    let result = operation();
    let work = counter.finish();
    (result, work)
}

pub fn deadline_exceeded() -> bool {
    deadline_exceeded_with_work(1)
}

/// Bound one magnitude-dependent operation even during setup, before a tactic
/// starts. An outer deadline cannot interrupt a single BigInt allocation, and
/// installing tactic-limit configuration alone does not create an active tactic.
/// Setup uses the configured simple-operation allowance; active tactics retain
/// their own allowance and also consume their cumulative work budget.
pub fn numeric_operation_work_exceeded(units: usize) -> bool {
    let active_limit =
        ACTIVE_TACTICS.with(|active| active.borrow().last().and_then(|active| active.work_limit));
    let limit = active_limit.unwrap_or_else(|| {
        TACTIC_WORK_LIMITS.with(|limits| limits.borrow().last().copied().unwrap_or_default().simple)
    });
    deadline_exceeded_with_work(units) || units > limit
}

/// Check the active limits before an operation with an explicit work cost.
/// Numeric kernels use this for magnitude-dependent work: a BigInt product
/// must consume its allowance before multiplication, not just count a unit
/// after the result has already been allocated.
pub fn deadline_exceeded_with_work(units: usize) -> bool {
    // Audit scopes suppress checkpoint charges as well as explicit records.
    // Keep checking existing limits and wall-clock containment below.
    let units = if UNCHARGED_WORK.with(Cell::get) {
        0
    } else {
        units
    };
    // A debug-build self-check's checkpoints charge nothing, exactly as its
    // direct records do not (`uncharged_debug_check`).
    #[cfg(debug_assertions)]
    let units = if UNCHARGED_DEBUG_CHECK.with(Cell::get) {
        0
    } else {
        units
    };
    let work = !charge_deterministic_work(units);
    let contained = expired_containment_bound().is_some();
    let pending = PENDING_LIMIT.with(|pending| pending.borrow().as_ref().map(|p| p.kind));
    let exceeded = work || contained || pending.is_some() || decision_fuel_exhausted();
    if contained && !work && pending.is_none() {
        capture_active_deadline_work();
    }
    exceeded
}

/// The length of the tightest crash-containment bound that has expired.
pub fn expired_containment_bound() -> Option<Duration> {
    let now = Instant::now();
    DEADLINES.with(|deadlines| {
        deadlines
            .borrow()
            .iter()
            .filter(|(deadline, _)| now >= *deadline)
            .map(|(_, limit)| *limit)
            .min()
    })
}

fn capture_active_deadline_work() {
    let should_capture = DEADLINE_CAPTURED.with(|captured| {
        let mut captured = captured.borrow_mut();
        let Some(current) = captured.last_mut() else {
            return false;
        };
        if *current {
            false
        } else {
            *current = true;
            true
        }
    });
    if !should_capture {
        return;
    }
    let active = ACTIVE_TACTICS
        .with(|tactics| {
            tactics
                .borrow()
                .last()
                .map(|active| ActiveVerificationWork::Tactic(active.event.clone()))
        })
        .or_else(|| {
            ACTIVE_PHASES.with(|phases| {
                phases
                    .borrow()
                    .last()
                    .copied()
                    .map(ActiveVerificationWork::Phase)
            })
        })
        .unwrap_or(ActiveVerificationWork::Driver);
    emit(VerificationEvent::DeadlineExceeded(active));
}

pub fn deadline_context() -> String {
    if let Some((_, context)) = exceeded_verification_stop() {
        return context;
    }
    if let Some(active) = ACTIVE_TACTICS.with(|active| active.borrow().last().cloned()) {
        return format!(
            "tactic `{}` in `{}` (class {}, statement {}, source tactic {})",
            active.event.tactic_name,
            active.event.claim,
            active.event.class,
            active.event.statement_index,
            active.event.source_index,
        );
    }
    active_phase_description().unwrap_or_else(|| "verification driver".to_string())
}

/// Formats a duration canonically for the CLI and diagnostics. Use whole minutes as `Nm`, whole seconds as `Ns`, and
/// anything else as `Nms`.
pub fn format_duration(duration: Duration) -> String {
    let milliseconds = duration.as_millis();
    if milliseconds.is_multiple_of(60_000) && milliseconds != 0 {
        format!("{}m", milliseconds / 60_000)
    } else if milliseconds.is_multiple_of(1_000) {
        format!("{}s", milliseconds / 1_000)
    } else {
        format!("{milliseconds}ms")
    }
}

/// How a message names a crash-containment bound of `limit`, with the
/// reminder that it is not a verdict about the proof.
pub fn containment_bound_description(limit: Duration) -> String {
    format!(
        "the {} wall-clock crash-containment bound (containment for a hung or CPU-starved run, not a verdict about the proof; verdicts come from deterministic work budgets)",
        format_duration(limit)
    )
}

/// Describes an ambient verification limit that has already fired, without
/// consuming another deterministic work unit.
///
/// Kernel queries conservatively return `false`/`None` when a cooperative
/// checkpoint observes a deadline or tactic limit. Error construction uses
/// this non-consuming probe so that a semantic-looking diagnostic produced
/// from that conservative answer cannot hide the active limit. Ordinary
/// bounded incompleteness (reasoning fuel, depth guards, and cycle cuts) does
/// not appear here.
pub fn exceeded_verification_limit_context() -> Option<String> {
    exceeded_verification_stop().map(|(_, context)| context)
}

pub fn exceeded_verification_stop() -> Option<(VerificationStop, String)> {
    if let Some(limit) = expired_containment_bound() {
        return Some((
            VerificationStop::WallClock,
            format!(
                "{}, stopped by {}",
                active_work_description(),
                containment_bound_description(limit)
            ),
        ));
    }
    if let Some(context) = exhausted_run_work_context() {
        return Some((VerificationStop::RunWork, context));
    }
    if let Some(pending) = PENDING_LIMIT.with(|pending| pending.borrow().clone()) {
        return Some((pending.kind, pending.message));
    }
    ACTIVE_TACTICS.with(|active| {
        let active = active.borrow();
        let tactic = active.last().filter(|tactic| tactic.work_exhausted)?;
        Some((
            VerificationStop::for_tactic(&tactic.event.class),
            format!(
                "tactic `{}` in `{}` exhausted its deterministic {} work budget",
                tactic.event.tactic_name, tactic.event.claim, tactic.event.class,
            ),
        ))
    })
}

/// Runs `operation` while recording the charged work of every tactic that
/// ends inside it. Tactic accounting runs exactly as under a budget, so this
/// is how budgets are calibrated: install no work limits
/// (`CLICK_DISABLE_TACTIC_BUDGETS`) so no cost is clipped, and read the work
/// every tactic would have charged. Operation spans are not measured.
pub fn collect_tactic_work<R>(operation: impl FnOnce() -> R) -> (R, Vec<TacticWorkSample>) {
    struct WorkSinkGuard;

    impl Drop for WorkSinkGuard {
        fn drop(&mut self) {
            TACTIC_WORK_SINKS.with(|sinks| sinks.borrow_mut().pop());
        }
    }

    let counter = WorkCounterGuard::enter();
    let counter_index = WORK_COUNTERS.with(|counters| counters.borrow().len() - 1);
    TACTIC_WORK_SINKS.with(|sinks| {
        sinks.borrow_mut().push(TacticWorkSink {
            counter_index,
            samples: Vec::new(),
        });
    });
    let sink_guard = WorkSinkGuard;
    let result = operation();
    let samples = TACTIC_WORK_SINKS.with(|sinks| {
        std::mem::take(
            &mut sinks
                .borrow_mut()
                .last_mut()
                .expect("tactic work sink should remain installed")
                .samples,
        )
    });
    drop(sink_guard);
    drop(counter);
    (result, samples)
}

struct TacticWorkSink {
    counter_index: usize,
    samples: Vec<TacticWorkSample>,
}

fn tactic_work_sample_start() -> Option<(usize, usize)> {
    TACTIC_WORK_SINKS.with(|sinks| {
        let index = sinks.borrow().last()?.counter_index;
        Some((
            index,
            WORK_COUNTERS.with(|counters| counters.borrow()[index]),
        ))
    })
}

fn record_tactic_work_sample(active: &ActiveTactic, failed: bool) {
    let Some((counter_index, start)) = active.work_sample_start else {
        return;
    };
    TACTIC_WORK_SINKS.with(|sinks| {
        if let Some(sink) = sinks.borrow_mut().last_mut()
            && sink.counter_index == counter_index
        {
            let end = WORK_COUNTERS.with(|counters| counters.borrow()[counter_index]);
            sink.samples.push(TacticWorkSample {
                tactic: active.event.clone(),
                work: active.work_used,
                inclusive_work: end - start,
                failed,
            });
        }
    });
}

fn tactic_work_sink_installed() -> bool {
    TACTIC_WORK_SINKS.with(|sinks| !sinks.borrow().is_empty())
}

/// Runs `operation` while collecting its structured verification events.
pub fn collect<R>(operation: impl FnOnce() -> R) -> (R, Vec<VerificationEvent>) {
    COLLECTORS.with(|collectors| collectors.borrow_mut().push(Vec::new()));
    let result = operation();
    let events = COLLECTORS.with(|collectors| {
        collectors
            .borrow_mut()
            .pop()
            .expect("verification event collector should remain installed")
    });
    (result, events)
}

/// `CLICK_TIMINGS` is read once per process: these checks run on every
/// measured operation, and `env::var_os` takes the environment lock and
/// allocates each time (about an eighth of all verifier time on
/// `examples/arena`).
fn timings_requested() -> bool {
    static REQUESTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *REQUESTED.get_or_init(|| std::env::var_os("CLICK_TIMINGS").is_some())
}

fn timing_starts_requested() -> bool {
    static REQUESTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *REQUESTED.get_or_init(|| std::env::var_os("CLICK_TIMING_STARTS").is_some())
}

pub fn enabled() -> bool {
    timings_requested()
        || COLLECTORS.with(|collectors| !collectors.borrow().is_empty())
        || tactic_work_sink_installed()
        || TACTIC_WORK_LIMITS.with(|limits| !limits.borrow().is_empty())
}

fn operation_measurement_enabled() -> bool {
    timings_requested() || COLLECTORS.with(|collectors| !collectors.borrow().is_empty())
}

/// Measures one named nested operation for profiler attribution without
/// making it a new deadline or accounting boundary.
pub fn measure_operation<T>(
    function: &str,
    claim: &str,
    name: impl Into<String>,
    operation: impl FnOnce() -> T,
) -> T {
    if !operation_measurement_enabled() {
        return operation();
    }
    let started = TacticInstant::now();
    let counter = WorkCounterGuard::enter();
    let name = name.into();
    open_operation_span(&name);
    let result = operation();
    close_operation_span();
    let work = counter.finish();
    attribute_tactic_operation_work(&name, work);
    emit(VerificationEvent::OperationFinished {
        function: function.to_string(),
        claim: claim.to_string(),
        name,
        elapsed: started.elapsed(),
        work,
    });
    result
}

/// Adds one finished operation span's work to the innermost active tactic's
/// attribution map, so a later budget exhaustion can name its consumers.
fn attribute_tactic_operation_work(name: &str, work: usize) {
    if work == 0 {
        return;
    }
    ACTIVE_TACTICS.with(|active| {
        if let Some(current) = active.borrow_mut().last_mut() {
            *current.named_work.entry(name.to_string()).or_default() += work;
        }
    });
}

thread_local! {
    /// The stack of operation spans currently open, each with the innermost
    /// tactic's work counter at entry. A budget exhausted mid-span reports
    /// these with their work so far, since their completed attribution does
    /// not exist yet.
    static OPEN_OPERATION_SPANS: RefCell<Vec<(String, usize)>> = const { RefCell::new(Vec::new()) };
}

fn open_operation_span(name: &str) {
    let entry_work = ACTIVE_TACTICS.with(|active| {
        active
            .borrow()
            .last()
            .map(|current| current.work_used)
            .unwrap_or(0)
    });
    OPEN_OPERATION_SPANS.with(|spans| spans.borrow_mut().push((name.to_string(), entry_work)));
}

fn close_operation_span() {
    OPEN_OPERATION_SPANS.with(|spans| {
        spans.borrow_mut().pop();
    });
}

/// RAII form of [`measure_operation`] for code whose control flow cannot be
/// placed in a closure (for example, a loop that mutates and moves outer
/// execution state). Dropping the guard records the completed span.
pub struct OperationTiming {
    measurement: Option<(String, String, String, TacticInstant, WorkCounterGuard)>,
}

impl OperationTiming {
    pub fn new(function: &str, claim: &str, name: impl Into<String>) -> Self {
        Self {
            measurement: operation_measurement_enabled().then(|| {
                let name = name.into();
                open_operation_span(&name);
                (
                    function.to_string(),
                    claim.to_string(),
                    name,
                    TacticInstant::now(),
                    WorkCounterGuard::enter(),
                )
            }),
        }
    }
}

impl Drop for OperationTiming {
    fn drop(&mut self) {
        let Some((function, claim, name, started, counter)) = self.measurement.take() else {
            return;
        };
        close_operation_span();
        let work = counter.finish();
        attribute_tactic_operation_work(&name, work);
        emit(VerificationEvent::OperationFinished {
            function,
            claim,
            name,
            elapsed: started.elapsed(),
            work,
        });
    }
}

/// One named verifier phase, from construction until drop, on every exit
/// path including an early `?`.
///
/// The open phases are what a limit's message names as running (a work
/// budget or the crash-containment bound that fires inside them says
/// "while running frontend > program-entry storage phase"), so every
/// phase of a run, including source loading and program-entry
/// construction before any tactic budget is installed, is named when a
/// limit stops it. Profiling (`CLICK_TIMINGS`, a collector)
/// additionally records its wall time. Phases are coarse, so emitting them
/// unconditionally costs a handful of events per run.
pub struct VerificationPhase {
    name: &'static str,
    started: Instant,
}

impl VerificationPhase {
    pub fn new(name: &'static str) -> Self {
        emit(VerificationEvent::PhaseStarted(name));
        Self {
            name,
            started: Instant::now(),
        }
    }
}

impl Drop for VerificationPhase {
    fn drop(&mut self) {
        emit(VerificationEvent::PhaseFinished {
            name: self.name,
            elapsed: self.started.elapsed(),
        });
    }
}

pub fn starts_enabled() -> bool {
    timing_starts_requested()
        || COLLECTORS.with(|collectors| !collectors.borrow().is_empty())
        || tactic_work_sink_installed()
        || TACTIC_WORK_LIMITS.with(|limits| !limits.borrow().is_empty())
}

pub fn emit(mut event: VerificationEvent) {
    match &mut event {
        VerificationEvent::PhaseStarted(name) => {
            ACTIVE_PHASES.with(|active| active.borrow_mut().push(name));
        }
        VerificationEvent::PhaseFinished { name, .. } => {
            ACTIVE_PHASES.with(|active| {
                let mut active = active.borrow_mut();
                if let Some(index) = active.iter().rposition(|candidate| candidate == name) {
                    active.remove(index);
                }
            });
        }
        VerificationEvent::TacticStarted(tactic) => {
            let work_limit = TACTIC_WORK_LIMITS.with(|limits| {
                limits
                    .borrow()
                    .last()
                    .and_then(|limits| limits.for_class(&tactic.class))
            });
            ACTIVE_TACTICS.with(|active| {
                active.borrow_mut().push(ActiveTactic {
                    event: tactic.clone(),
                    started_at: TacticInstant::now(),
                    work_used: 0,
                    work_sample_start: tactic_work_sample_start(),
                    work_limit,
                    work_exhausted: false,
                    named_work: std::collections::BTreeMap::new(),
                });
            });
        }
        VerificationEvent::TacticFinished {
            tactic,
            elapsed,
            work,
        } => {
            ACTIVE_TACTICS.with(|active| {
                let now = TacticInstant::now();
                let mut active = active.borrow_mut();
                if let Some(index) = active
                    .iter()
                    .rposition(|candidate| &candidate.event == tactic)
                {
                    let finished = active.remove(index);
                    *elapsed = now.duration_since(finished.started_at);
                    *work = finished.work_used;
                    record_tactic_work_sample(&finished, false);
                }
            });
        }
        VerificationEvent::TacticFailed(tactic) => {
            ACTIVE_TACTICS.with(|active| {
                let mut active = active.borrow_mut();
                if let Some(index) = active
                    .iter()
                    .rposition(|candidate| &candidate.event == tactic)
                {
                    let failed = active.remove(index);
                    record_tactic_work_sample(&failed, true);
                }
            });
        }
        VerificationEvent::TacticWorkBudgetExceeded { .. } => {}
        _ => {}
    }
    COLLECTORS.with(|collectors| {
        if let Some(collector) = collectors.borrow_mut().last_mut() {
            collector.push(event.clone());
        }
    });
    if timings_requested() {
        eprintln!("{}", render_legacy(&event));
    }
}

fn tactic_fields(tactic: &TacticEvent) -> String {
    format!(
        "{} {} {} class {} statement {} source {}",
        tactic.claim,
        tactic.tactic_index,
        tactic.tactic_name,
        tactic.class,
        tactic.statement_index,
        tactic.source_index,
    )
}

fn render_legacy(event: &VerificationEvent) -> String {
    match event {
        VerificationEvent::Source(path) => format!("click timing: source {}", path.display()),
        VerificationEvent::PhaseStarted(name) => format!("click timing: started phase {name}"),
        VerificationEvent::PhaseFinished { name, elapsed } => {
            format!("click timing: phase {name} {:.6}s", elapsed.as_secs_f64())
        }
        VerificationEvent::TacticStarted(tactic) => {
            format!("click timing: started tactic {}", tactic_fields(tactic))
        }
        VerificationEvent::TacticFinished {
            tactic,
            elapsed,
            work,
        } => format!(
            "click timing: tactic {} {:.6}s work {work}",
            tactic_fields(tactic),
            elapsed.as_secs_f64()
        ),
        VerificationEvent::TacticFailed(tactic) => {
            format!("click timing: failed tactic {}", tactic_fields(tactic))
        }
        VerificationEvent::TacticWorkBudgetExceeded {
            tactic,
            used,
            limit,
        } => format!(
            "click timing: tactic work budget exceeded {} used {used} limit {limit}",
            tactic_fields(tactic)
        ),
        VerificationEvent::FunctionFinished { name, elapsed } => {
            format!(
                "click timing: function {name} {:.3}s",
                elapsed.as_secs_f64()
            )
        }
        VerificationEvent::ContractExecutionFinished { function, elapsed } => format!(
            "click timing: contract execution {function} {:.6}s",
            elapsed.as_secs_f64()
        ),
        VerificationEvent::ContractClaimsFinished { function, elapsed } => format!(
            "click timing: contract claims {function} {:.6}s",
            elapsed.as_secs_f64()
        ),
        VerificationEvent::ClaimPathsPrepared {
            function,
            count,
            elapsed,
        } => format!(
            "click timing: claim paths {function} prepared {count} in {:.6}s",
            elapsed.as_secs_f64()
        ),
        VerificationEvent::ClaimFinished {
            function,
            key,
            elapsed,
        } => format!(
            "click timing: claim {function} {key} {:.6}s",
            elapsed.as_secs_f64()
        ),
        VerificationEvent::ProofClaimFinished {
            function,
            claim,
            elapsed,
        } => format!(
            "click timing: proof claim {function} {claim} {:.6}s",
            elapsed.as_secs_f64()
        ),
        VerificationEvent::OperationFinished {
            function,
            claim,
            name,
            elapsed,
            work,
        } => format!(
            "click timing: operation {name} {function} {claim} {:.6}s {work} work",
            elapsed.as_secs_f64(),
        ),
        VerificationEvent::DeadlineExceeded(active) => {
            format!("click timing: deadline exceeded in {active:?}")
        }
        VerificationEvent::LoopCloserProof => "click timing: loop closer proof".to_string(),
        VerificationEvent::Diagnostic(message) => format!("click timing: {message}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A memo entry built by an earlier function costs the next function
    /// what computing it there would: its first use charges it and its
    /// dependencies once, and later uses in the same function are free.
    #[test]
    fn memo_entries_charge_each_function_as_if_computed_there() {
        let (charges, work) = measure_deterministic_work(|| {
            let (_, leaf) = MemoCharge::compute([], || record_deterministic_work(3));
            let ((), parent) = MemoCharge::compute([leaf.clone()], || {
                record_deterministic_work(5);
            });
            // An entry that computes another inside it does not count that
            // work as its own.
            let ((), outer) = MemoCharge::compute([], || {
                record_deterministic_work(2);
                MemoCharge::compute([], || record_deterministic_work(7));
            });
            let built = measure_deterministic_work(|| {
                MemoCharge::hit(&parent);
                MemoCharge::hit(&leaf);
                MemoCharge::hit(&outer);
            })
            .1;
            advance_memo_generation();
            let next = measure_deterministic_work(|| {
                MemoCharge::hit(&parent);
                MemoCharge::hit(&leaf);
                MemoCharge::hit(&parent);
                MemoCharge::hit(&outer);
            })
            .1;
            (built, next)
        });
        assert_eq!(charges, (0, 3 + 5 + 2 + 7));
        assert_eq!(work, 3 + 5 + 2 + 7 + charges.1);
    }

    #[test]
    fn nested_collectors_are_independent() {
        let (_, outer) = collect(|| {
            emit(VerificationEvent::Diagnostic("outer one".to_string()));
            let (_, inner) = collect(|| {
                emit(VerificationEvent::Diagnostic("inner".to_string()));
            });
            assert_eq!(inner.len(), 1);
            emit(VerificationEvent::Diagnostic("outer two".to_string()));
        });
        assert_eq!(outer.len(), 2);
    }

    fn tactic(class: &str, index: usize) -> TacticEvent {
        TacticEvent {
            source_tactic_path: None,
            claim: "9:1".to_string(),
            tactic_index: index,
            tactic_name: format!("{class}_work"),
            class: class.to_string(),
            statement_index: index,
            source_index: index,
        }
    }

    #[test]
    fn default_tactic_limits_are_deterministic_work_budgets() {
        with_default_tactic_limits(|| {
            assert_eq!(
                TACTIC_WORK_LIMITS.with(|limits| limits.borrow().last().copied()),
                Some(TacticWorkLimits::default()),
                "verification should retain deterministic tactic bounds"
            );
        });
    }

    #[test]
    fn every_tactic_class_has_a_deterministic_work_budget() {
        let limits = TacticWorkLimits {
            simple: 1,
            smart: 1,
            control: 1,
        };
        for class in ["simple", "smart", "control"] {
            let (_, events) = with_tactic_work_limits(limits, || {
                collect(|| {
                    let tactic = tactic(class, 0);
                    emit(VerificationEvent::TacticStarted(tactic.clone()));
                    assert!(!deadline_exceeded(), "one unit should fit");
                    assert!(deadline_exceeded(), "the second unit should exhaust");
                    assert!(deadline_context().contains("deterministic"));
                    emit(VerificationEvent::TacticFailed(tactic));
                })
            });
            assert!(events.iter().any(|event| matches!(
                event,
                VerificationEvent::TacticWorkBudgetExceeded {
                    tactic,
                    used: 2,
                    limit: 1,
                } if tactic.class == class
            )));
            assert!(
                !events
                    .iter()
                    .any(|event| matches!(event, VerificationEvent::DeadlineExceeded(_))),
                "work exhaustion must not masquerade as a real-time deadline"
            );
        }
    }

    #[test]
    fn weighted_work_consumes_the_active_tactic_budget_before_an_operation() {
        let limits = TacticWorkLimits {
            simple: 100,
            smart: 100,
            control: 100,
        };
        for class in ["simple", "smart", "control"] {
            let (((), work), events) = with_tactic_work_limits(limits, || {
                collect(|| {
                    measure_deterministic_work(|| {
                        let tactic = tactic(class, 0);
                        emit(VerificationEvent::TacticStarted(tactic.clone()));
                        assert!(!deadline_exceeded_with_work(60));
                        assert!(!deadline_exceeded_with_work(40));
                        assert!(deadline_exceeded_with_work(1));
                        assert!(deadline_context().contains("deterministic"));
                        emit(VerificationEvent::TacticFailed(tactic));
                    })
                })
            });
            assert_eq!(work, 101);
            assert!(events.iter().any(|event| matches!(
                event,
                VerificationEvent::TacticWorkBudgetExceeded {
                    tactic,
                    used: 101,
                    limit: 100,
                } if tactic.class == class
            )));
        }
    }

    #[test]
    fn recorded_work_consumes_the_active_tactic_budget() {
        let limits = TacticWorkLimits {
            simple: 10,
            smart: 10,
            control: 10,
        };
        for class in ["simple", "smart", "control"] {
            let tactic = tactic(class, 0);
            let ((((), measured), samples), events) = with_tactic_work_limits(limits, || {
                collect(|| {
                    collect_tactic_work(|| {
                        measure_deterministic_work(|| {
                            emit(VerificationEvent::TacticStarted(tactic.clone()));
                            record_deterministic_work(9);
                            assert!(
                                exceeded_verification_limit_context().is_none(),
                                "nine recorded units fit a ten-unit budget"
                            );
                            assert!(!deadline_exceeded(), "the tenth unit still fits");
                            assert!(
                                deadline_exceeded(),
                                "recorded units and checkpoint units share one budget"
                            );
                            emit(VerificationEvent::TacticFailed(tactic.clone()));
                        })
                    })
                })
            });
            assert_eq!(measured, 11, "the scaling counter sees the same units");
            assert_eq!(
                samples,
                vec![TacticWorkSample {
                    tactic: tactic.clone(),
                    work: 11,
                    inclusive_work: 11,
                    failed: true,
                }]
            );
            assert!(events.iter().any(|event| matches!(
                event,
                VerificationEvent::TacticWorkBudgetExceeded {
                    used: 11,
                    limit: 10,
                    ..
                }
            )));
        }
    }

    #[test]
    fn tactic_work_samples_include_nested_work_on_each_tactic() {
        let solve = tactic("smart", 0);
        let check = tactic("simple", 1);
        let (_, samples) = collect_tactic_work(|| {
            record_deterministic_work(100);
            emit(VerificationEvent::TacticStarted(solve.clone()));
            record_deterministic_work(2);
            emit(VerificationEvent::TacticStarted(check.clone()));
            record_deterministic_work(5);
            emit(VerificationEvent::TacticFailed(check));
            record_deterministic_work(3);
            emit(VerificationEvent::TacticFailed(solve));
            record_deterministic_work(100);
        });
        assert_eq!(samples.len(), 2);
        assert_eq!((samples[0].work, samples[0].inclusive_work), (5, 5));
        assert_eq!((samples[1].work, samples[1].inclusive_work), (5, 10));
    }

    #[test]
    fn exhaustion_inside_a_record_is_reported_once_at_the_next_checkpoint() {
        let limits = TacticWorkLimits {
            simple: 100,
            smart: 100,
            control: 100,
        };
        let tactic = tactic("simple", 3);
        let (_, events) = with_tactic_work_limits(limits, || {
            collect(|| {
                emit(VerificationEvent::TacticStarted(tactic.clone()));
                record_deterministic_work(60);
                record_deterministic_work(60);
                let context = exceeded_verification_limit_context()
                    .expect("a record past the budget leaves a pending limit");
                assert!(
                    context.contains(
                        "exhausted its deterministic simple work budget after 120 units (100 limit"
                    ),
                    "{context}"
                );
                assert!(
                    context.contains("a slow simple tactic is a Click engine bug"),
                    "{context}"
                );
                // Later records and checkpoints keep failing without
                // re-reporting or growing the reported cost.
                record_deterministic_work(1_000);
                assert!(deadline_exceeded());
                assert!(deadline_exceeded_with_work(5));
                assert_eq!(deadline_context(), context);
                emit(VerificationEvent::TacticFailed(tactic.clone()));
            })
        });
        let reports = events
            .iter()
            .filter(|event| matches!(event, VerificationEvent::TacticWorkBudgetExceeded { .. }))
            .collect::<Vec<_>>();
        assert_eq!(
            reports,
            vec![&VerificationEvent::TacticWorkBudgetExceeded {
                tactic,
                used: 120,
                limit: 100,
            }]
        );
        assert!(
            !events
                .iter()
                .any(|event| matches!(event, VerificationEvent::DeadlineExceeded(_))),
            "work exhaustion must not masquerade as a real-time deadline"
        );
    }

    #[test]
    fn recorded_work_outside_a_tactic_charges_only_the_scaling_counter() {
        let limits = TacticWorkLimits {
            simple: 1,
            smart: 1,
            control: 1,
        };
        let ((), work) = with_tactic_work_limits(limits, || {
            measure_deterministic_work(|| {
                record_deterministic_work(50);
                assert!(exceeded_verification_limit_context().is_none());
                assert!(!deadline_exceeded());
            })
        });
        assert_eq!(work, 51);
    }

    #[test]
    fn exhausted_work_budget_names_its_operation_spans() {
        let limits = TacticWorkLimits {
            simple: 1000,
            smart: 4,
            control: 1000,
        };
        with_tactic_work_limits(limits, || {
            let ((), _events) = collect(|| {
                let tactic = tactic("smart", 0);
                emit(VerificationEvent::TacticStarted(tactic.clone()));
                measure_operation("kernel", "test", "completed probe span", || {
                    assert!(!deadline_exceeded(), "the first unit should fit");
                });
                measure_operation("kernel", "test", "exhausting probe span", || {
                    while !deadline_exceeded() {}
                    let context = deadline_context();
                    assert!(
                        context.contains("exhausting probe span"),
                        "the open span at exhaustion should be named: {context}"
                    );
                    assert!(
                        context.contains("completed probe span"),
                        "completed spans before exhaustion should be named: {context}"
                    );
                });
                emit(VerificationEvent::TacticFailed(tactic));
            });
        });
    }

    #[test]
    fn nested_tactic_work_is_not_charged_to_its_control_parent() {
        let limits = TacticWorkLimits {
            simple: 1,
            smart: 1,
            control: 1,
        };
        with_tactic_work_limits(limits, || {
            let parent = tactic("control", 0);
            let child = tactic("simple", 1);
            emit(VerificationEvent::TacticStarted(parent.clone()));
            emit(VerificationEvent::TacticStarted(child.clone()));
            assert!(!deadline_exceeded());
            emit(VerificationEvent::TacticFinished {
                tactic: child,
                elapsed: Duration::ZERO,
                work: 0,
            });
            assert!(
                !deadline_exceeded(),
                "the parent should still have its own first unit"
            );
            assert!(deadline_exceeded());
            emit(VerificationEvent::TacticFailed(parent));
        });
    }

    #[test]
    fn sleeping_does_not_consume_deterministic_tactic_work() {
        let limits = TacticWorkLimits {
            simple: 1,
            smart: 1,
            control: 1,
        };
        let tactic = tactic("smart", 0);
        let (_, events) = with_tactic_work_limits(limits, || {
            collect(|| {
                emit(VerificationEvent::TacticStarted(tactic.clone()));
                std::thread::sleep(Duration::from_millis(10));
                assert!(!deadline_exceeded());
                emit(VerificationEvent::TacticFinished {
                    tactic: tactic.clone(),
                    elapsed: Duration::ZERO,
                    work: 0,
                });
            })
        });
        assert!(events.iter().any(|event| matches!(
            event,
            VerificationEvent::TacticFinished {
                tactic: finished,
                work: 1,
                ..
            } if finished == &tactic
        )));
    }

    #[cfg(unix)]
    #[test]
    fn tactic_clock_does_not_charge_descheduled_wall_time() {
        let start = TacticInstant::now();
        assert!(start.thread_cpu.is_some());
        std::thread::sleep(Duration::from_millis(50));
        assert!(
            start.elapsed() < Duration::from_millis(25),
            "a sleeping verifier thread should consume negligible tactic budget"
        );
    }

    #[cfg(unix)]
    #[test]
    fn collected_tactic_duration_uses_the_tactic_cpu_clock() {
        let tactic = tactic("smart", 0);
        let (_, events) = collect(|| {
            emit(VerificationEvent::TacticStarted(tactic.clone()));
            std::thread::sleep(Duration::from_millis(50));
            emit(VerificationEvent::TacticFinished {
                tactic: tactic.clone(),
                elapsed: Duration::from_secs(1),
                work: 0,
            });
        });
        let elapsed = events
            .iter()
            .find_map(|event| match event {
                VerificationEvent::TacticFinished {
                    tactic: finished,
                    elapsed,
                    ..
                } if finished == &tactic => Some(*elapsed),
                _ => None,
            })
            .expect("the finished tactic should be collected");
        assert!(
            elapsed < Duration::from_millis(25),
            "structured tactic timing should exclude descheduled wall time: {elapsed:?}"
        );
    }

    #[test]
    fn project_deadline_captures_each_active_tactic_class_before_unwinding() {
        for class in ["simple", "smart", "control"] {
            let (_, events) = with_deadline(Duration::ZERO, || {
                collect(|| {
                    let active = tactic(class, 0);
                    emit(VerificationEvent::TacticStarted(active.clone()));
                    assert!(deadline_exceeded());
                    let context = deadline_context();
                    assert!(
                        context.contains("crash-containment bound")
                            && context.contains("not a verdict about the proof")
                            && context.contains(&format!("`{class}_work`")),
                        "{context}"
                    );
                    emit(VerificationEvent::TacticFailed(active));
                })
            });
            assert!(events.iter().any(|event| matches!(
                event,
                VerificationEvent::DeadlineExceeded(ActiveVerificationWork::Tactic(active))
                    if active.class == class
            )));
        }
    }

    #[test]
    fn project_deadline_captures_named_verifier_phases_before_scope_cleanup() {
        for phase in ["frontend", "environment", "certification", "verifier-core"] {
            let (_, events) = with_deadline(Duration::ZERO, || {
                collect(|| {
                    emit(VerificationEvent::PhaseStarted(phase));
                    assert!(deadline_exceeded());
                    assert!(
                        deadline_context()
                            .contains("stopped by the 0s wall-clock crash-containment bound")
                    );
                    emit(VerificationEvent::PhaseFinished {
                        name: phase,
                        elapsed: Duration::ZERO,
                    });
                })
            });
            assert!(events.iter().any(|event| matches!(
                event,
                VerificationEvent::DeadlineExceeded(ActiveVerificationWork::Phase(active))
                    if active == &phase
            )));
        }
    }

    #[test]
    fn a_whole_run_work_budget_charges_work_inside_and_outside_tactics() {
        let limits = TacticWorkLimits {
            simple: 1_000,
            smart: 1_000,
            control: 1_000,
        };
        let (_, events) = with_tactic_work_limits(limits, || {
            collect(|| {
                with_run_work_limit(10, || {
                    // Driver work outside any tactic charges the run budget.
                    record_deterministic_work(6);
                    assert_eq!(run_work_used(), Some(6));
                    let tactic = tactic("simple", 0);
                    emit(VerificationEvent::TacticStarted(tactic.clone()));
                    record_deterministic_work(3);
                    assert!(!deadline_exceeded(), "the tenth unit still fits");
                    assert!(deadline_exceeded(), "the eleventh unit exhausts the run");
                    let context = deadline_context();
                    assert!(
                        context.contains(
                            "exhausted its deterministic whole-run work budget after 11 units (10 limit) while running tactic `simple_work`"
                        ),
                        "{context}"
                    );
                    // It stays exhausted without re-reporting.
                    record_deterministic_work(100);
                    assert!(deadline_exceeded());
                    assert_eq!(deadline_context(), context);
                    emit(VerificationEvent::TacticFailed(tactic));
                });
                assert!(
                    exceeded_verification_limit_context().is_none(),
                    "leaving the run budget clears its pending limit"
                );
            })
        });
        assert!(
            !events.iter().any(|event| matches!(
                event,
                VerificationEvent::DeadlineExceeded(_)
                    | VerificationEvent::TacticWorkBudgetExceeded { .. }
            )),
            "run-budget exhaustion is neither a wall-clock bound nor a tactic budget"
        );
    }

    #[test]
    fn whole_run_work_budgets_nest_and_the_tighter_one_fires() {
        with_run_work_limit(100, || {
            record_deterministic_work(50);
            with_run_work_limit(5, || {
                record_deterministic_work(5);
                assert!(deadline_exceeded());
                assert!(deadline_context().contains("(5 limit)"));
            });
            assert_eq!(run_work_used(), Some(56));
            assert!(!deadline_exceeded(), "the outer budget still has room");
        });
    }

    #[test]
    fn uncharged_scopes_suppress_checkpoint_work_and_restore_accounting() {
        with_run_work_limit(3, || {
            let ((), work) = measure_deterministic_work(|| {
                record_deterministic_work(1);
                without_charging(|| {
                    record_deterministic_work(100);
                    assert!(!deadline_exceeded_with_work(100));
                    without_charging(|| assert!(!deadline_exceeded()));
                });
                assert_eq!(run_work_used(), Some(1));
                assert!(!deadline_exceeded());
            });
            assert_eq!(work, 2);
            assert!(deadline_exceeded_with_work(2));
            without_charging(|| assert!(deadline_exceeded()));
        });
    }

    #[test]
    fn deterministic_work_measurements_include_nested_and_driver_checkpoints() {
        let (((), inner), outer) = measure_deterministic_work(|| {
            assert!(!deadline_exceeded());
            let measured = measure_deterministic_work(|| {
                assert!(!deadline_exceeded());
                assert!(!deadline_exceeded());
            });
            assert!(!deadline_exceeded());
            measured
        });

        assert_eq!(inner, 2);
        assert_eq!(outer, 4);
    }

    #[test]
    fn named_operation_events_include_deterministic_work() {
        let (_, events) = collect(|| {
            measure_operation("function", "claim", "measured operation", || {
                assert!(!deadline_exceeded());
                assert!(!deadline_exceeded());
            });
            let _timing = OperationTiming::new("function", "claim", "guarded operation");
            assert!(!deadline_exceeded());
        });

        assert!(events.iter().any(|event| matches!(
            event,
            VerificationEvent::OperationFinished { name, work: 2, .. }
                if name == "measured operation"
        )));
        assert!(events.iter().any(|event| matches!(
            event,
            VerificationEvent::OperationFinished { name, work: 1, .. }
                if name == "guarded operation"
        )));
    }
}

/// Where checking derived a prerequisite that no fact states exactly, by a
/// search whose result the proof does not retain. Simple tactics, `step()`
/// and the `loop {}` walk included, never search; this census is the
/// ratchet that keeps them so.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum HiddenPrerequisiteRoute {
    /// A premise a tactic proved by searching the proof context after the
    /// exact lookup missed. The rule names the tactic site.
    TacticSearch,
}

/// The count of hidden prerequisite derivations by route and by the top rule
/// of the derivation (or `"proves"` where the search records none).
pub type HiddenPrerequisiteCensus =
    std::collections::BTreeMap<(HiddenPrerequisiteRoute, &'static str), usize>;

static HIDDEN_PREREQUISITE_CENSUS: std::sync::Mutex<HiddenPrerequisiteCensus> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static HIDDEN_PREREQUISITES_ON_THREAD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Hidden prerequisite derivations recorded on this thread so far. A caller
/// compares two readings to attribute derivations to one operation.
#[cfg(any(test, feature = "test-support"))]
pub fn hidden_prerequisites_on_thread() -> usize {
    HIDDEN_PREREQUISITES_ON_THREAD.with(std::cell::Cell::get)
}

/// Takes and clears the census.
pub fn take_hidden_prerequisite_census() -> HiddenPrerequisiteCensus {
    std::mem::take(
        &mut *HIDDEN_PREREQUISITE_CENSUS
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner),
    )
}

/// The ratchet: `None` when every route and rule matches its pin, otherwise a
/// message naming each that rose (a new hidden derivation, which must not
/// land) or fell (lower its pin). A `partial` census, from one shard of a
/// partitioned corpus, can only show a rise: a shard above the whole
/// corpus's pin has one, while a shard below it says nothing about the total.
pub fn hidden_prerequisite_census_mismatch(
    census: &HiddenPrerequisiteCensus,
    expected: &[((HiddenPrerequisiteRoute, &'static str), usize)],
    partial: bool,
) -> Option<String> {
    let expected = expected
        .iter()
        .copied()
        .collect::<std::collections::BTreeMap<_, _>>();
    let keys = census
        .keys()
        .chain(expected.keys())
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let mut report = Vec::new();
    for key in keys {
        let was = expected.get(&key).copied().unwrap_or(0);
        let now = census.get(&key).copied().unwrap_or(0);
        if now > was {
            report.push(format!(
                "hidden prerequisite {key:?} rose from {was} to {now}: simple checking derived a prerequisite it does not retain"
            ));
        } else if now < was && !partial {
            report.push(format!(
                "hidden prerequisite {key:?} fell from {was} to {now}: lower its pin to {now}"
            ));
        }
    }
    if report.is_empty() {
        return None;
    }
    report.push(format!("hidden prerequisite census now: {census:?}"));
    Some(report.join("\n"))
}

/// How many derivation edges were dropped for pointing at a state that is
/// not younger than their result, by edge kind and by whether the result was
/// its own base.
///
/// A self edge (`"Store (self)"`) is the documented no-op: the state did
/// not change, so there is nothing to record. A *backwards* edge is not:
/// the step ended on an older node, which keeps that node's history and
/// leaves everything in between recorded nowhere. Counting the two apart is
/// how a corpus run says whether any producer still does the second.
pub type BackwardsMemoryDerivationCensus = std::collections::BTreeMap<&'static str, usize>;

static BACKWARDS_MEMORY_DERIVATION_CENSUS: std::sync::Mutex<BackwardsMemoryDerivationCensus> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

pub(crate) fn record_backwards_memory_derivation(kind: &'static str, onto_itself: bool) {
    // Only the genuinely backwards ones are counted. A self edge is the
    // state saying it did not change, which every store of an already
    // stored value produces and which loses no history.
    if onto_itself {
        return;
    }
    *BACKWARDS_MEMORY_DERIVATION_CENSUS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .entry(kind)
        .or_default() += 1;
}

/// Takes and clears the census.
pub fn take_backwards_memory_derivation_census() -> BackwardsMemoryDerivationCensus {
    std::mem::take(
        &mut *BACKWARDS_MEMORY_DERIVATION_CENSUS
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner),
    )
}

#[cfg(test)]
mod hidden_prerequisite_census_tests {
    use super::*;

    #[test]
    fn a_shard_reports_only_rises_and_a_whole_run_reports_both() {
        let key = (HiddenPrerequisiteRoute::TacticSearch, "And");
        let census = HiddenPrerequisiteCensus::from([(key, 3)]);
        assert!(hidden_prerequisite_census_mismatch(&census, &[(key, 3)], false).is_none());
        assert!(hidden_prerequisite_census_mismatch(&census, &[(key, 4)], true).is_none());
        let fell = hidden_prerequisite_census_mismatch(&census, &[(key, 4)], false)
            .expect("a whole run below its pin must lower the pin");
        assert!(fell.contains("fell from 4 to 3"), "{fell}");
        let rose = hidden_prerequisite_census_mismatch(&census, &[(key, 2)], true)
            .expect("a shard above the whole-corpus pin is a rise");
        assert!(rose.contains("rose from 2 to 3"), "{rose}");
    }
}

#[cfg(test)]
mod checking_budget_tests {
    use super::*;
    fn search() -> TacticEvent {
        TacticEvent {
            source_tactic_path: None,
            claim: "budget_probe".into(),
            tactic_index: 0,
            tactic_name: "solve".into(),
            class: "smart".into(),
            statement_index: 3,
            source_index: 4,
        }
    }
    fn limits() -> TacticWorkLimits {
        TacticWorkLimits {
            simple: 10,
            smart: 100,
            control: 100,
        }
    }
    #[test]
    fn one_expensive_check_inside_search_reports_engine_defect() {
        with_tactic_work_limits(limits(), || {
            let (_, events) = collect(|| {
                let tactic = search();
                emit(VerificationEvent::TacticStarted(tactic.clone()));
                let (_, measured) = measure_deterministic_work(|| {
                    let _outer = CheckingWorkScope::new("outer", 2);
                    let _inner = CheckingWorkScope::new("selected lookup", 1);
                    record_deterministic_work(11);
                });
                assert_eq!(measured, 11);
                let message = deadline_context();
                assert!(message.contains("selected lookup"), "{message}");
                assert!(message.contains("engine performance defect"), "{message}");
                assert!(
                    message.contains("solve") && message.contains("source tactic 4"),
                    "{message}"
                );
                emit(VerificationEvent::TacticFinished {
                    tactic,
                    elapsed: Duration::ZERO,
                    work: 0,
                });
            });
            assert!(
                events.iter().any(|event| matches!(
                    event,
                    VerificationEvent::TacticFinished { work: 11, .. }
                ))
            );
        });
    }
    #[test]
    fn many_cheap_checks_exhaust_search_instead() {
        with_tactic_work_limits(limits(), || {
            let tactic = search();
            emit(VerificationEvent::TacticStarted(tactic.clone()));
            for _ in 0..21 {
                let _scope = CheckingWorkScope::new("cheap check", 1);
                record_deterministic_work(5);
            }
            let message = deadline_context();
            assert!(message.contains("smart search is heuristic"), "{message}");
            assert!(!message.contains("engine performance defect"), "{message}");
            emit(VerificationEvent::TacticFailed(tactic));
        });
    }
    #[test]
    fn whole_run_stop_takes_precedence_over_search_exhaustion() {
        with_tactic_work_limits(limits(), || {
            with_run_work_limit(100, || {
                let tactic = search();
                emit(VerificationEvent::TacticStarted(tactic.clone()));
                record_deterministic_work(101);
                let (kind, context) = exceeded_verification_stop().unwrap();
                assert_eq!(kind, VerificationStop::RunWork);
                assert!(
                    context.contains("whole-run work budget") && context.contains("solve"),
                    "{context}"
                );
                emit(VerificationEvent::TacticFailed(tactic));
            });
        });
    }

    #[test]
    fn checking_allowance_scales_with_selected_input_outside_tactics() {
        with_tactic_work_limits(limits(), || {
            let _scope = CheckingWorkScope::new("selected input", 4);
            record_deterministic_work(35);
            assert!(PENDING_LIMIT.with(|pending| pending.borrow().is_none()));
            record_deterministic_work(6);
            assert!(deadline_context().contains("outside a written tactic"));
        });
    }
}

/// Per-verifier-thread accounting of the first changes to empty memory indexes.
/// Query scopes catch any attempt to start such an index during lookup.
#[cfg(any(test, feature = "test-support"))]
pub mod memory_index {
    use std::cell::{Cell, RefCell};
    use std::collections::BTreeMap;

    #[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
    pub enum Site {
        Input,
        Query,
    }

    #[derive(Default, Debug, PartialEq, Eq)]
    pub struct Count {
        pub calls: usize,
        pub items: usize,
    }

    pub type Census = BTreeMap<Site, Count>;

    thread_local! {
        static CENSUS: RefCell<BTreeMap<(Site, usize), Count>> = const { RefCell::new(BTreeMap::new()) };
        static QUERY: Cell<bool> = const { Cell::new(false) };
    }

    pub(crate) struct Query(bool);

    pub(crate) fn query() -> Query {
        Query(QUERY.replace(true))
    }

    impl Drop for Query {
        fn drop(&mut self) {
            QUERY.set(self.0);
        }
    }

    pub(crate) fn record_input(origin: usize, items: usize) {
        if items != 0 {
            CENSUS.with_borrow_mut(|census| {
                let site = if QUERY.get() {
                    Site::Query
                } else {
                    Site::Input
                };
                let count = census.entry((site, origin)).or_default();
                count.calls += 1;
                count.items += items;
            });
        }
    }

    pub fn take() -> Census {
        take_for(None)
    }

    /// Isolate a producer's first batch from other resource contexts
    /// created by the same operation. Always report every query.
    pub(crate) fn take_for(origin: Option<usize>) -> Census {
        let mut totals = Census::new();
        for ((site, input), count) in CENSUS.take() {
            if site == Site::Query || origin.is_none_or(|target| target == input) {
                let total = totals.entry(site).or_default();
                total.calls += count.calls;
                total.items += count.items;
            }
        }
        totals
    }

    #[test]
    fn nested_memory_queries_restore_the_enclosing_census_site() {
        let _ = take();
        {
            let _outer = query();
            {
                let _inner = query();
                record_input(0, 2);
            }
            record_input(0, 3);
        }
        record_input(0, 7);
        let counts = take();
        assert_eq!(counts[&Site::Query], Count { calls: 2, items: 5 });
        assert_eq!(counts[&Site::Input], Count { calls: 1, items: 7 });
        assert!(take().is_empty());
    }
}
