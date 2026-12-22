//! Shared helpers for the Click command-line binaries and test harnesses.
//!
//! These reconcile driver code that was previously duplicated (with drift)
//! across `click-verify`, `click-expand`, `click-audit`, `click-profile`, and
//! the integration-test harnesses: one-based source locations, human-readable
//! durations, structured tactic budgets, project discovery, and a bounded
//! worker pool.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

/// Environment variables that are part of Click's documented command and
/// repository-tooling surface. Debug-only probes are intentionally excluded.
pub const PUBLIC_ENVIRONMENT_VARIABLES: &[&str] = &[
    "CLICK_TIMINGS",
    "CLICK_TIMING_STARTS",
    "CLICK_FULL_DIAGNOSTICS",
    "MDTEST_FILTER",
    "CLICK_EXAMPLE",
    "CLICK_RUN_QUARANTINED",
    "CLICK_TACTIC_WORK_REPORT",
    "CLICK_DISABLE_TACTIC_BUDGETS",
];

/// Stable identifiers for documented command targets, selection rules,
/// defaults, output modes, and exit boundaries. Option spellings and
/// environment variables have separate registries.
pub const PUBLIC_CLI_BEHAVIORS: &[&str] = &[
    "shared.duration-syntax",
    "shared.exit-status",
    "import.lock",
    "import.source-selection",
    "import.validation",
    "import.trust-boundary",
    "verify.target.sidecar",
    "verify.target.location",
    "verify.target.project",
    "verify.target.collection",
    "verify.selection.incremental",
    "verify.default.time-limit",
    "verify.default.work-limit",
    "verify.output",
    "profile.target.sidecar",
    "profile.target.project",
    "profile.target.collection",
    "profile.target.mdtest",
    "profile.target.mdtests-directory",
    "profile.default.smart-threshold",
    "profile.default.simple-threshold",
    "profile.default.control-threshold",
    "profile.default.time-limit",
    "profile.default.work-limit",
    "profile.default.top",
    "profile.output.report",
    "profile.output.partial",
    "expand.target.sidecar",
    "expand.target.mdtest",
    "expand.selection.location",
    "expand.selection.claim",
    "expand.default.time-limit",
    "expand.default.work-limit",
    "expand.output.stdout",
    "expand.output.path",
    "expand.output.in-place",
    "expand.exit.atomic-failure",
    "audit.target.sidecar",
    "audit.target.project",
    "audit.target.collection",
    "audit.target.mdtest",
    "audit.target.mdtests-directory",
    "audit.target.repository",
    "audit.selection.claim",
    "audit.selection.changed-since",
    "audit.selection.start-at",
    "audit.default.session-work-limit",
    "audit.default.expansion-work-limit",
    "audit.default.verification-work-limit",
    "audit.default.session-time-limit",
    "audit.default.expansion-time-limit",
    "audit.default.verification-time-limit",
    "audit.default.performance-slack",
    "audit.default.time-limit",
    "audit.output.progress",
    "audit.output.resume",
    "audit.output.summary",
    "audit.check.fixed-point",
    "audit.check.performance",
];

use crate::instrumentation::{TacticEvent, VerificationEvent};
use crate::surface::ClickProject;
pub use click_verifier::inputs::*;

/// Parses a one-based `PATH:LINE:COLUMN` source location.
///
/// The location is split from the right so paths may contain colons. Lines
/// and columns are one-based; zero values are rejected.
pub fn parse_source_location(source: &str) -> Result<(PathBuf, usize, usize), String> {
    let (path_and_line, column) = source
        .rsplit_once(':')
        .ok_or_else(|| format!("invalid source location `{source}`; expected PATH:LINE:COLUMN"))?;
    let (path, line) = path_and_line
        .rsplit_once(':')
        .ok_or_else(|| format!("invalid source location `{source}`; expected PATH:LINE:COLUMN"))?;
    if path.is_empty() {
        return Err("source path must not be empty".to_string());
    }
    let line = line
        .parse::<usize>()
        .map_err(|_| format!("invalid source line `{line}`"))?;
    let column = column
        .parse::<usize>()
        .map_err(|_| format!("invalid source column `{column}`"))?;
    if line == 0 || column == 0 {
        return Err("source lines and columns are one-based".to_string());
    }
    Ok((PathBuf::from(path), line, column))
}

/// Parses `PATH:LINE:COLUMN` or `PATH:LINE`. When the last two segments are
/// both numbers they are the line and column; otherwise a numeric last
/// segment is the line and the column is omitted.
pub fn parse_source_line_location(source: &str) -> Result<(PathBuf, usize, Option<usize>), String> {
    if looks_like_source_location(source) {
        let (path, line, column) = parse_source_location(source)?;
        return Ok((path, line, Some(column)));
    }
    let expected =
        || format!("invalid source location `{source}`; expected PATH:LINE or PATH:LINE:COLUMN");
    let (path, line) = source.rsplit_once(':').ok_or_else(expected)?;
    if path.is_empty() {
        return Err("source path must not be empty".to_string());
    }
    if line.is_empty() || !line.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(expected());
    }
    let line = line
        .parse::<usize>()
        .map_err(|_| format!("invalid source line `{line}`"))?;
    if line == 0 {
        return Err("source lines and columns are one-based".to_string());
    }
    Ok((PathBuf::from(path), line, None))
}

/// A claim argument naming a source location, `FILE:LINE` or
/// `FILE:LINE:COLUMN`, where `FILE` is a sidecar (`.click`) or mdtest
/// (`.md`): the location, or why it is malformed. `None` for any other
/// argument, which is a claim label: a label never ends in a `.click` or
/// `.md` path and a line number.
pub fn parse_claim_location(
    argument: &str,
) -> Option<Result<(PathBuf, usize, Option<usize>), String>> {
    let numeric = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    let (rest, last) = argument.rsplit_once(':')?;
    let path = match rest.rsplit_once(':') {
        Some((path, line)) if numeric(line) && numeric(last) => path,
        _ if numeric(last) => rest,
        _ => return None,
    };
    let source_file = Path::new(path)
        .extension()
        .is_some_and(|extension| extension == "click" || extension == "md");
    source_file.then(|| parse_source_line_location(argument))
}

/// The claim whose clause or proof covers a location of a sidecar's Click
/// source (or, with `project`, of its entry module), resolved against the
/// sidecar's inputs ([`crate::surface::claim_at`]).
pub fn claim_at(
    project: Option<&ClickProject>,
    click_source: &str,
    inputs: &VerificationInput,
    line: usize,
    column: Option<usize>,
    scope: crate::surface::ClaimLocationScope,
) -> Result<crate::surface::SourceClaim, crate::surface::ClaimLocationError> {
    crate::surface::claim_at(
        project,
        click_source,
        &inputs.program_inputs(),
        line,
        column,
        scope,
    )
}

/// A claim location failure as the user wrote the location: `path` and
/// lines of the file, which sit `line_offset` lines before the Click
/// source's (an mdtest's preceding markdown), with the claims the location
/// could have meant.
pub fn describe_claim_location_error(
    path: &Path,
    line_offset: usize,
    line: usize,
    column: Option<usize>,
    error: &crate::surface::ClaimLocationError,
) -> String {
    let location = |line: usize, column: Option<usize>| {
        let line = line + line_offset;
        column.map_or_else(
            || format!("{}:{line}", path.display()),
            |column| format!("{}:{line}:{column}", path.display()),
        )
    };
    let mut message = format!("{}: {}", location(line, column), error.reason);
    for candidate in &error.candidates {
        message.push_str(&format!(
            "\n  {} `{}`",
            location(candidate.position.line, Some(candidate.position.column)),
            crate::surface::display_source_names(candidate.label.as_str())
        ));
    }
    message
}

/// Resolves a claim argument that names a location of `target`, the file a
/// command reads, `FILE:LINE[:COLUMN]` ([`parse_claim_location`]), to the
/// claim covering it. Lines are lines of `target`, whose Click source starts
/// after `line_offset` lines (an mdtest's preceding markdown). `None` when
/// the argument is a claim label. `scope` says whether a loop phase written
/// in a proof script names itself or the proof that writes it.
pub fn claim_at_argument(
    argument: &str,
    target: &Path,
    line_offset: usize,
    project: Option<&ClickProject>,
    click_source: &str,
    inputs: &VerificationInput,
    scope: crate::surface::ClaimLocationScope,
) -> Option<Result<crate::surface::SourceClaim, String>> {
    let argument = crate::surface::strip_printed_owner(argument);
    let location = parse_claim_location(argument)?;
    Some(location.and_then(|(path, line, column)| {
        if !same_file(&path, target) {
            return Err(format!(
                "`{argument}` names a location in `{}`, but the command reads `{}`; a claim location names a line of that file",
                path.display(),
                target.display()
            ));
        }
        let click_line = line
            .checked_sub(line_offset)
            .filter(|line| *line > 0)
            .ok_or_else(|| {
                format!(
                    "{}:{line}: the line is before the ```click block, which starts on line {}",
                    path.display(),
                    line_offset + 1
                )
            })?;
        claim_at(project, click_source, inputs, click_line, column, scope).map_err(|error| {
            describe_claim_location_error(&path, line_offset, click_line, column, &error)
        })
    }))
}

/// Whether `named` and `target` are the same file, as `--claim FILE:LINE`
/// must name the file the command reads.
/// Whether a path a claim name or location gives names `target`. A claim
/// is named by its file as diagnostics print it, which for a project entry
/// or an mdtest is the file's name rather than the path the command was
/// given, so a name that is not a path from here matches the target it ends.
pub fn same_file(named: &Path, target: &Path) -> bool {
    match (fs::canonicalize(named), fs::canonicalize(target)) {
        (Ok(named), Ok(target)) => named == target,
        (Err(_), Ok(canonical)) => {
            named == target || target.ends_with(named) || canonical.ends_with(named)
        }
        _ => named == target || target.ends_with(named),
    }
}

/// Returns true when the argument is shaped like `PATH:LINE:COLUMN`, meaning
/// it ends in two colon-separated all-digit segments.
///
/// This decides whether a command-line argument selects a source location or
/// names a whole file; malformed locations (for example zero-based lines)
/// still shape-match and report their validation error through
/// [`parse_source_location`].
pub fn looks_like_source_location(argument: &str) -> bool {
    let Some((path_and_line, column)) = argument.rsplit_once(':') else {
        return false;
    };
    let Some((path, line)) = path_and_line.rsplit_once(':') else {
        return false;
    };
    !path.is_empty()
        && !line.is_empty()
        && !column.is_empty()
        && line.bytes().all(|byte| byte.is_ascii_digit())
        && column.bytes().all(|byte| byte.is_ascii_digit())
}

/// Parses a human-readable duration.
///
/// Accepts `ms`, `s`, and `m` suffixes; a bare number is interpreted as
/// seconds. Zero durations are rejected.
pub fn parse_duration(source: &str) -> Result<Duration, String> {
    let source = source.trim();
    let (digits, multiplier) = if let Some(digits) = source.strip_suffix("ms") {
        (digits, 1_u128)
    } else if let Some(digits) = source.strip_suffix('s') {
        (digits, 1_000)
    } else if let Some(digits) = source.strip_suffix('m') {
        (digits, 60_000)
    } else {
        (source, 1_000)
    };
    let amount = digits.trim().parse::<u128>().map_err(|_| {
        format!(
            "invalid duration `{source}`; use milliseconds, seconds, or minutes (for example `500ms`, `30s`, or `2m`)"
        )
    })?;
    let milliseconds = amount
        .checked_mul(multiplier)
        .ok_or_else(|| format!("duration `{source}` is too large"))?;
    if milliseconds == 0 {
        return Err("duration must be greater than zero".to_string());
    }
    Ok(Duration::from_millis(u64::try_from(milliseconds).map_err(
        |_| format!("duration `{source}` is too large"),
    )?))
}

pub use crate::instrumentation::format_duration;

/// Formats a measured duration for reports, keeping fractional precision
/// (for example `1.250s` or `750ms`). This does not round-trip through
/// [`parse_duration`].
pub fn format_fractional_duration(duration: Duration) -> String {
    let milliseconds = duration.as_secs_f64() * 1_000.0;
    if milliseconds >= 1_000.0 {
        format!("{:.3}s", milliseconds / 1_000.0)
    } else {
        format!("{milliseconds:.0}ms")
    }
}

/// Per-class tactic time *reporting* thresholds (owner ruling 2026-07-31): a
/// slow SIMPLE tactic is an engine bug. A successful slow SMART tactic is an
/// expansion candidate; a failed SMART search should be decomposed unless it
/// missed its enforced bound or produced a tooling-quality failure. These are
/// `click profile`'s default reporting thresholds and the structured-violation
/// diagnostics below. They never decide a verdict: enforcement is the
/// deterministic per-class work budget in `instrumentation::TacticWorkLimits`
/// and the whole-run work budget of [`RunLimits`]. Crossing a reporting
/// threshold is a finding to investigate; exhausting a work budget fails the
/// proof on every machine under every load.
pub const DEFAULT_SIMPLE_TACTIC_LIMIT: Duration = Duration::from_millis(500);
pub const DEFAULT_SMART_TACTIC_LIMIT: Duration = Duration::from_secs(2);
pub const DEFAULT_CONTROL_TACTIC_LIMIT: Duration = Duration::from_secs(6);

/// The wall-clock bound every command-line tool applies by default, and the
/// meaning of each tool's `--time-limit`: crash containment for a genuinely
/// hung or CPU-starved run, never a verdict about a proof. It sits far above
/// what a loaded machine takes for any run the deterministic work budgets
/// accept, and a run it stops says it was stopped by containment.
pub const CRASH_CONTAINMENT_TIME_LIMIT: Duration = Duration::from_secs(10 * 60);

/// Deterministic whole-run work budget of one `click verify` (and `click
/// profile`) target: one sidecar, one mdtest, or one selected proof unit.
/// Directory verification applies it independently to each sidecar, so one
/// expensive project cannot consume the following projects' budget. It
/// counts the units the tactic budgets are charged
/// (`instrumentation::measure_deterministic_work`), including driver,
/// certification, and lowering work outside any tactic.
///
/// Calibration (2026-09-26, base `a8ad65f7`, `scripts/measure-tactic-work.sh`,
/// which records each fixture's whole verification as a `run` row): over 36
/// example sidecars and 2,354 mdtests, p50 = 2,591, p95 = 46,701, p99 =
/// 138,621, and the largest whole-run costs are `examples/arena`'s
/// `arena_cells.click` at 6,536,557 units, the next an mdtest at 1,124,531,
/// and `examples/owned-vector` at 540,079; the largest example project in
/// total is `examples/arena` at the same 6,536,557. 50,000,000 gives the
/// largest 7.6x headroom. It also stays below what the crash-containment
/// bound admits on a loaded machine (about 110,000 units a second at a load
/// average of 18 is 66 million units in ten minutes), so for any run this
/// budget accepts, containment is not what decides. A project larger than
/// the corpus raises it with `--work-limit`.
pub const DEFAULT_VERIFY_WORK_LIMIT: usize = 50_000_000;

/// Deterministic work budget of each phase of one `click expand`
/// invocation: generating the expansion, and separately checking the
/// generated certificate. Each is `click verify`'s budget: finding a proof
/// fits the budget a verification gets, and the expanded proof is valid
/// within that budget on its own. The largest expansion `click audit`
/// measured on 2026-09-26 (base `8a223dd2`) was under half a million units.
pub const DEFAULT_EXPANSION_WORK_LIMIT: usize = DEFAULT_VERIFY_WORK_LIMIT;

/// The two bounds a command-line tool puts on one run: the deterministic
/// work budget, which is the verdict, and the wall-clock crash-containment
/// bound, which only stops a hung run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RunLimits {
    /// Deterministic work units the whole run may spend (`--work-limit`),
    /// or, under [`with_phased_run_limits`], each phase may spend.
    pub work: usize,
    /// Wall-clock crash-containment bound (`--time-limit`).
    pub time: Duration,
}

impl RunLimits {
    pub const fn verify() -> Self {
        Self {
            work: DEFAULT_VERIFY_WORK_LIMIT,
            time: CRASH_CONTAINMENT_TIME_LIMIT,
        }
    }

    pub const fn expand() -> Self {
        Self {
            work: DEFAULT_EXPANSION_WORK_LIMIT,
            time: CRASH_CONTAINMENT_TIME_LIMIT,
        }
    }
}

/// Runs one command-line operation under `limits`: its deterministic
/// whole-run work budget decides, at the same checkpoint on every machine,
/// whether the run may continue, and its wall-clock bound only contains a
/// hung run. A failure after the wall-clock bound expired says, before the
/// verifier's own message, that containment stopped the run and that this is
/// not a verdict about the proof.
///
/// This and [`with_phased_run_limits`] are the only routes by which a
/// shipped tool installs a wall-clock bound; `tests/documentation.rs`
/// enforces that.
pub fn with_run_limits<R>(
    tool: &str,
    limits: RunLimits,
    operation: impl FnOnce() -> Result<R, String>,
) -> Result<R, String> {
    run_with_limits(tool, limits, false, operation)
}

/// Runs a command whose phases are budgeted separately as
/// [`with_run_limits`] runs one operation, except that `limits.work` is not
/// one whole-run budget: each phase spends at most `limits.work` under
/// [`within_phase_work_limit`], and its exhaustion names the phase. The
/// wall-clock containment bound still covers the whole command.
pub fn with_phased_run_limits<R>(
    tool: &str,
    limits: RunLimits,
    operation: impl FnOnce() -> Result<R, String>,
) -> Result<R, String> {
    run_with_limits(tool, limits, true, operation)
}

/// Runs one phase of a [`with_phased_run_limits`] command under its own
/// deterministic work budget of `work` units.
pub fn within_phase_work_limit<R>(
    phase: &'static str,
    work: usize,
    operation: impl FnOnce() -> R,
) -> R {
    crate::instrumentation::with_phase_work_limit(phase, work, operation)
}

fn run_with_limits<R>(
    tool: &str,
    limits: RunLimits,
    phased: bool,
    operation: impl FnOnce() -> Result<R, String>,
) -> Result<R, String> {
    let started = std::time::Instant::now();
    let bounded = || {
        let result = operation();
        (result, crate::instrumentation::exhausted_run_work_context())
    };
    let (result, exhausted) = if phased {
        within_containment_bound(limits.time, bounded)
    } else {
        within_run_limits(limits, bounded)
    };
    let elapsed = started.elapsed();
    match result {
        Err(message) if elapsed >= limits.time => Err(format!(
            "timed out:\n  {tool} was stopped after {} by {}; rerun on a less loaded machine or raise `--time-limit`\n{}",
            format_fractional_duration(elapsed),
            crate::instrumentation::containment_bound_description(limits.time),
            message.strip_prefix("timed out:\n").unwrap_or(&message),
        )),
        result => report_work_exhaustion(tool, result, exhausted),
    }
}

/// Installs both of `limits`' bounds around `operation`; [`with_run_limits`]
/// is the ordinary route.
pub fn within_run_limits<R>(limits: RunLimits, operation: impl FnOnce() -> R) -> R {
    within_containment_bound(limits.time, || {
        crate::instrumentation::with_run_work_limit(limits.work, operation)
    })
}

/// Installs a phase's work and crash-containment bounds with an independent
/// cooperative stopping point for a paced, multi-phase command. Reaching
/// `deadline` interrupts that command; it is not a verdict about a proof.
/// The noncooperative watchdog retains the configured phase bound.
pub fn within_run_limits_until<R>(
    limits: RunLimits,
    deadline: Instant,
    operation: impl FnOnce() -> R,
) -> R {
    within_containment_bound_until(limits.time, Some(deadline), || {
        crate::instrumentation::with_run_work_limit(limits.work, operation)
    })
}

/// Installs only the wall-clock crash-containment bound, for a tool that
/// spends one bound over several work budgets and inspects the outcome
/// itself (`click profile`, which contains a whole project while each
/// sidecar spends its own [`within_work_limit`]).
pub fn within_containment_bound<R>(time: Duration, operation: impl FnOnce() -> R) -> R {
    within_containment_bound_until(time, None, operation)
}

fn within_containment_bound_until<R>(
    time: Duration,
    deadline: Option<Instant>,
    operation: impl FnOnce() -> R,
) -> R {
    let _watchdog = PROCESS_CRASH_CONTAINMENT
        .load(Ordering::Relaxed)
        .then(|| ProcessWatchdog::start(time));
    // The debug CLI regression deliberately stops polling. Library callers
    // never enable process containment, and release builds omit this hook.
    #[cfg(debug_assertions)]
    if _watchdog.is_some() && std::env::var_os("CLICK_DEBUG_BLOCK_VERIFIER").is_some() {
        loop {
            thread::park();
        }
    }
    let cooperative_time = deadline.map_or(time, |deadline| {
        time.min(deadline.saturating_duration_since(Instant::now()))
    });
    crate::instrumentation::with_deadline(cooperative_time, operation)
}

static PROCESS_CRASH_CONTAINMENT: AtomicBool = AtomicBool::new(false);

/// Enable the CLI process's noncooperative crash-containment backup.
/// Library verification keeps cooperative limits and never exits its host.
#[doc(hidden)]
pub fn enable_process_crash_containment() {
    PROCESS_CRASH_CONTAINMENT.store(true, Ordering::Relaxed);
}

struct ProcessWatchdog {
    cancel: std::sync::mpsc::Sender<()>,
    worker: Option<thread::JoinHandle<()>>,
}

impl ProcessWatchdog {
    fn start(time: Duration) -> Self {
        let (cancel, receiver) = std::sync::mpsc::channel();
        let worker = thread::Builder::new()
            .name("click-containment".to_string())
            .spawn(move || {
                if matches!(
                    receiver.recv_timeout(time),
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout)
                ) {
                    eprintln!(
                        "timed out:\n  click stopped by wall-clock crash-containment bound after {}",
                        format_fractional_duration(time)
                    );
                    std::process::exit(1);
                }
            })
            .expect("could not start process containment watchdog");
        Self {
            cancel,
            worker: Some(worker),
        }
    }
}

impl Drop for ProcessWatchdog {
    fn drop(&mut self) {
        let _ = self.cancel.send(());
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}

/// Runs `operation` under its own deterministic whole-run work budget of
/// `limit` units, failing it if it spent past the budget as
/// [`with_run_limits`] does.
pub fn within_work_limit<R>(
    tool: &str,
    limit: usize,
    operation: impl FnOnce() -> Result<R, String>,
) -> Result<R, String> {
    let (result, exhausted) = crate::instrumentation::with_run_work_limit(limit, || {
        let result = operation();
        (result, crate::instrumentation::exhausted_run_work_context())
    });
    report_work_exhaustion(tool, result, exhausted)
}

/// Fails a run that spent past its whole-run budget. A search that failed
/// because the budget ran out can report an earlier alternative's failure
/// instead; the budget is what stopped the run, so say so first. A run is
/// never green past its budget.
fn report_work_exhaustion<R>(
    tool: &str,
    result: Result<R, String>,
    stop_context: Option<String>,
) -> Result<R, String> {
    let Some(context) = stop_context else {
        return result;
    };
    match result {
        Err(message) if message.starts_with("work limit reached:") => Err(message),
        Err(message) if message.contains(&context) => {
            Err(format!("work limit reached:\n  {message}"))
        }
        result => {
            let details = result
                .err()
                .map(|message| format!("\n  Details from where the verifier stopped:\n{message}"))
                .unwrap_or_default();
            Err(format!(
                "work limit reached:\n  {tool} stopped because {context}{details}"
            ))
        }
    }
}

/// Parses a `--work-limit` value: a positive count of deterministic work
/// units, with optional `_` or `,` digit separators.
pub fn parse_work_limit(source: &str) -> Result<usize, String> {
    let digits = source.replace(['_', ','], "");
    digits
        .parse::<usize>()
        .ok()
        .filter(|units| *units > 0)
        .ok_or_else(|| {
            format!("work limit `{source}` must be a positive whole number of work units")
        })
}

fn tactic_budget(class: &str) -> Option<(Duration, &'static str)> {
    match class {
        "simple" => Some((
            DEFAULT_SIMPLE_TACTIC_LIMIT,
            "a slow simple tactic is a Click engine bug",
        )),
        "smart" => Some((
            DEFAULT_SMART_TACTIC_LIMIT,
            "smart search is heuristic; expand a success, otherwise use smaller or explicit simple tactics",
        )),
        "control" => Some((
            DEFAULT_CONTROL_TACTIC_LIMIT,
            "a slow control tactic is a Click engine bug",
        )),
        _ => None,
    }
}

#[derive(Clone, Debug)]
struct TacticBudgetViolation {
    message: String,
}

fn structured_tactic_budget_findings(events: &[VerificationEvent]) -> Vec<TacticBudgetViolation> {
    let mut open: Vec<(TacticEvent, Duration)> = Vec::new();
    let mut violations = Vec::new();
    for event in events {
        match event {
            VerificationEvent::TacticStarted(tactic) => {
                open.push((tactic.clone(), Duration::ZERO));
            }
            VerificationEvent::TacticFinished {
                tactic, elapsed, ..
            } => {
                let nested = match open.iter().rposition(|(candidate, _)| candidate == tactic) {
                    Some(index) => {
                        let (_, nested) = open.remove(index);
                        open.truncate(index);
                        nested
                    }
                    None => Duration::ZERO,
                };
                if let Some((_, parent_nested)) = open.last_mut() {
                    *parent_nested += *elapsed;
                }
                let exclusive = elapsed.saturating_sub(nested);
                let Some((budget, consequence)) = tactic_budget(&tactic.class) else {
                    violations.push(TacticBudgetViolation {
                        message: format!(
                            "unrecognized tactic class `{}` (structured timing drift)",
                            tactic.class
                        ),
                    });
                    continue;
                };
                if exclusive > budget {
                    violations.push(TacticBudgetViolation {
                        message: format!(
                            "{} {} {} class {} statement {} source {}: {:.3} s exclusive, over the {} {} budget — {consequence}",
                            tactic.claim,
                            tactic.tactic_index,
                            tactic.tactic_name,
                            tactic.class,
                            tactic.statement_index,
                            tactic.source_index,
                            exclusive.as_secs_f64(),
                            format_duration(budget),
                            tactic.class,
                        ),
                    });
                }
            }
            _ => {}
        }
    }
    violations
}

/// Checks structured tactic events against the production class budgets.
/// Performance diagnostics and tests use it without parsing stderr.
pub fn structured_tactic_budget_violations(events: &[VerificationEvent]) -> Vec<String> {
    structured_tactic_budget_findings(events)
        .into_iter()
        .map(|violation| violation.message)
        .collect()
}

/// Quotes one argument for a POSIX-shell command printed for the user.
///
/// Shell operators such as redirection are not arguments and should be
/// written separately by the caller.
pub fn shell_quote(word: &str) -> String {
    if !word.is_empty()
        && word
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b"/._:-".contains(&byte))
    {
        word.to_string()
    } else {
        format!("'{}'", word.replace('\'', "'\\''"))
    }
}

/// Runs `run` over every item using a bounded worker pool, collecting every
/// failure instead of stopping at the first.
///
/// Failures are returned as `(index, message)` pairs in item order.
pub fn run_parallel<T, F>(items: &[T], workers: usize, run: F) -> Vec<(usize, String)>
where
    T: Sync,
    F: Fn(&T) -> Result<(), String> + Sync,
{
    run_parallel_with_worker(items, workers, thread::Builder::new, run)
}

/// Like [`run_parallel`], with a worker factory for pools that run
/// verification on the workers themselves.
pub fn run_parallel_with_worker<T, F>(
    items: &[T],
    workers: usize,
    worker: impl Fn() -> thread::Builder,
    run: F,
) -> Vec<(usize, String)>
where
    T: Sync,
    F: Fn(&T) -> Result<(), String> + Sync,
{
    let next = AtomicUsize::new(0);
    let failures = Mutex::new(Vec::new());
    let work = || loop {
        let index = next.fetch_add(1, Ordering::Relaxed);
        let Some(item) = items.get(index) else {
            break;
        };
        if let Err(message) = run(item) {
            failures
                .lock()
                .expect("a worker panicked while recording a failure")
                .push((index, message));
        }
    };
    thread::scope(|scope| {
        for _ in 0..workers.max(1) {
            worker()
                .spawn_scoped(scope, work)
                .expect("failed to start worker");
        }
    });
    let mut failures = failures
        .into_inner()
        .expect("a worker panicked while recording a failure");
    failures.sort_by_key(|(index, _)| *index);
    failures
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tactic(index: usize, name: &str, class: &str) -> TacticEvent {
        TacticEvent {
            source_tactic_path: None,
            claim: "4:1".to_string(),
            tactic_index: index,
            tactic_name: name.to_string(),
            class: class.to_string(),
            statement_index: index,
            source_index: index,
        }
    }

    #[test]
    fn structured_budget_violations_flag_each_class_over_its_own_budget() {
        let events = vec![
            VerificationEvent::TacticStarted(tactic(0, "step", "simple")),
            VerificationEvent::TacticFinished {
                tactic: tactic(0, "step", "simple"),
                elapsed: Duration::from_millis(700),
                work: 0,
            },
            VerificationEvent::TacticStarted(tactic(1, "solve", "smart")),
            VerificationEvent::TacticFinished {
                tactic: tactic(1, "solve", "smart"),
                elapsed: Duration::from_millis(1_900),
                work: 0,
            },
        ];
        let violations = structured_tactic_budget_violations(&events);
        assert_eq!(violations.len(), 1, "{violations:?}");
        assert!(violations[0].contains("4:1 0 step"), "{violations:?}");
        assert!(violations[0].contains("simple budget"), "{violations:?}");
    }

    #[test]
    fn smart_budget_violation_recommends_proof_decomposition() {
        let events = vec![
            VerificationEvent::TacticStarted(tactic(0, "execute_until", "smart")),
            VerificationEvent::TacticFinished {
                tactic: tactic(0, "execute_until", "smart"),
                elapsed: Duration::from_millis(2_100),
                work: 0,
            },
        ];
        let violations = structured_tactic_budget_violations(&events);
        assert_eq!(violations.len(), 1, "{violations:?}");
        assert!(
            violations[0].contains("smaller or explicit simple tactics"),
            "{violations:?}"
        );
    }

    #[test]
    fn structured_budget_violations_use_exclusive_time_for_containers() {
        // The smart container reports 2.5 s but 2.4 s of it is the nested
        // simple step; only the simple step is over its own budget.
        let events = vec![
            VerificationEvent::TacticStarted(tactic(0, "cases", "smart")),
            VerificationEvent::TacticStarted(tactic(1, "step", "simple")),
            VerificationEvent::TacticFinished {
                tactic: tactic(1, "step", "simple"),
                elapsed: Duration::from_millis(2_400),
                work: 0,
            },
            VerificationEvent::TacticFinished {
                tactic: tactic(0, "cases", "smart"),
                elapsed: Duration::from_millis(2_500),
                work: 0,
            },
        ];
        let violations = structured_tactic_budget_violations(&events);
        assert_eq!(violations.len(), 1, "{violations:?}");
        assert!(violations[0].contains("4:1 1 step"), "{violations:?}");
    }

    #[test]
    fn an_exhausted_whole_run_budget_is_named_before_the_error_it_caused() {
        let limits = RunLimits {
            work: 10,
            time: CRASH_CONTAINMENT_TIME_LIMIT,
        };
        // A search that ran out of budget and reported an earlier
        // alternative's failure.
        let masked = with_run_limits("click verify", limits, || -> Result<(), String> {
            crate::instrumentation::record_deterministic_work(11);
            Err("`normalize` goal did not normalize to true".to_string())
        })
        .expect_err("an exhausted budget fails the run");
        assert!(
            masked.starts_with(
                "work limit reached:\n  click verify stopped because the run exhausted its deterministic whole-run work budget after 11 units (10 limit)"
            ) && masked.ends_with("`normalize` goal did not normalize to true"),
            "{masked}"
        );
        // A run is never green past its budget.
        let green = with_run_limits("click verify", limits, || {
            crate::instrumentation::record_deterministic_work(11);
            Ok(())
        })
        .expect_err("a run past its budget is not green");
        assert!(
            green.contains("after 11 units (10 limit)")
                && !green.contains("Details from where the verifier stopped"),
            "{green}"
        );
        // A message that already names the stop only needs the heading.
        let named = with_run_limits("click verify", limits, || -> Result<(), String> {
            crate::instrumentation::record_deterministic_work(11);
            assert!(crate::instrumentation::deadline_exceeded());
            Err(crate::instrumentation::deadline_context())
        })
        .expect_err("an exhausted budget fails the run");
        assert!(
            named.starts_with(
                "work limit reached:\n  the run exhausted its deterministic whole-run work budget"
            ),
            "{named}"
        );
        // Within the budget, the operation's result stands.
        assert_eq!(
            with_run_limits("click verify", limits, || Ok::<_, String>(7)),
            Ok(7)
        );
    }

    #[test]
    fn structured_budget_violations_are_empty_for_a_fast_run() {
        let events = vec![
            VerificationEvent::TacticStarted(tactic(0, "step", "simple")),
            VerificationEvent::TacticFinished {
                tactic: tactic(0, "step", "simple"),
                elapsed: Duration::from_millis(10),
                work: 0,
            },
        ];
        assert_eq!(
            structured_tactic_budget_violations(&events),
            Vec::<String>::new()
        );
    }

    #[test]
    fn structured_budget_violations_report_class_drift() {
        let events = vec![
            VerificationEvent::TacticStarted(tactic(0, "step", "brandnew")),
            VerificationEvent::TacticFinished {
                tactic: tactic(0, "step", "brandnew"),
                elapsed: Duration::from_secs(9),
                work: 0,
            },
        ];
        let violations = structured_tactic_budget_violations(&events);
        assert_eq!(violations.len(), 1, "{violations:?}");
        assert!(
            violations[0].contains("unrecognized tactic class"),
            "{violations:?}"
        );
    }

    #[test]
    fn parses_source_locations_from_the_right_and_one_based() {
        assert_eq!(
            parse_source_location("dir:with:colon/example.click:12:5"),
            Ok((PathBuf::from("dir:with:colon/example.click"), 12, 5))
        );
        assert!(parse_source_location("example.click:0:5").is_err());
        assert!(parse_source_location("example.click:5:0").is_err());
        assert!(parse_source_location("example.click:12").is_err());
        assert!(parse_source_location(":12:5").is_err());
    }

    #[test]
    fn recognizes_location_shaped_arguments() {
        assert!(looks_like_source_location("example.click:12:5"));
        assert!(looks_like_source_location(
            "dir:with:colon/example.click:0:5"
        ));
        assert!(!looks_like_source_location("example.click"));
        assert!(!looks_like_source_location("example.click:12"));
        assert!(!looks_like_source_location("example.click:12:abc"));
        assert!(!looks_like_source_location("example.click:12:"));
    }

    #[test]
    fn parses_duration_units_and_plain_seconds() {
        assert_eq!(parse_duration("250ms"), Ok(Duration::from_millis(250)));
        assert_eq!(parse_duration("30s"), Ok(Duration::from_secs(30)));
        assert_eq!(parse_duration("2m"), Ok(Duration::from_secs(120)));
        assert_eq!(parse_duration("7"), Ok(Duration::from_secs(7)));
        assert!(parse_duration("0").is_err());
        assert!(parse_duration("0ms").is_err());
        assert!(parse_duration("later").is_err());
        assert!(parse_duration("").is_err());
    }

    #[test]
    fn formatted_durations_round_trip_through_parsing() {
        for duration in [
            Duration::from_millis(250),
            Duration::from_secs(30),
            Duration::from_secs(60),
            Duration::from_secs(90),
            Duration::from_secs(120),
        ] {
            let formatted = format_duration(duration);
            assert_eq!(parse_duration(&formatted), Ok(duration), "{formatted}");
        }
        assert_eq!(format_duration(Duration::from_secs(120)), "2m");
        assert_eq!(format_duration(Duration::from_secs(30)), "30s");
        assert_eq!(format_duration(Duration::from_millis(250)), "250ms");
    }

    #[test]
    fn fractional_durations_keep_measurement_precision() {
        assert_eq!(
            format_fractional_duration(Duration::from_millis(1_250)),
            "1.250s"
        );
        assert_eq!(
            format_fractional_duration(Duration::from_millis(750)),
            "750ms"
        );
    }

    #[test]
    fn shell_words_are_quoted_for_copy_paste_commands() {
        assert_eq!(shell_quote("plain/path.click:2:3"), "plain/path.click:2:3");
        assert_eq!(shell_quote("a path/file.click"), "'a path/file.click'");
        assert_eq!(shell_quote("it's.click"), "'it'\\''s.click'");
        assert_eq!(shell_quote(""), "''");
    }

    #[test]
    fn parallel_runs_collect_every_failure_in_order() {
        let items = (0..20).collect::<Vec<usize>>();
        let failures = run_parallel(&items, 4, |item| {
            if item % 3 == 0 {
                Err(format!("item {item} failed"))
            } else {
                Ok(())
            }
        });
        assert_eq!(
            failures,
            (0..20)
                .filter(|item| item % 3 == 0)
                .map(|item| (item, format!("item {item} failed")))
                .collect::<Vec<_>>()
        );
    }
}
