use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::process::Command;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use crate::git::{git_commit_id, git_repo_root, git_show};
use click::cli::{
    self, MdTestExpectation, TargetSelection, VerificationInput, containing_directory,
    find_mdtests, format_duration, looks_like_mdtest, parse_duration, prepare_mdtest_inputs,
    read_lone_sidecar_inputs, select_targets, shell_quote, source_refs,
};
use click::surface::display_source_names;
use click::surface::{
    ClickProject, ProgramVerificationSession, ProofSourceIndex, SourcePosition,
    VerifiedProgramTheorem, c_incremental_selection, claim_ids, claim_in_rewritten_source,
    claim_owners, click_import_sites, expand_c_claim_source_by_label,
    expand_c_prepared_claim_source_by_label, expand_program_prepared_claim_source_by_label,
    expand_project_claim_source_by_label, expand_verified_function_claim_source_by_label,
    project_smart_tactic_source_sites, project_tactic_source_position, smart_tactic_source_sites,
    tactic_source_position, verify_project_at, verify_sources_at, verifying_source_paths,
};
#[cfg(test)]
use click::surface::{
    expand_c_prepared_tactic_source_at, expand_c_tactic_source_at,
    expand_program_prepared_tactic_source_at, expand_project_tactic_source_at,
};

/// Each phase's wall-clock bound is crash containment only: a phase is judged
/// by its deterministic work, so machine load cannot change a verdict.
const DEFAULT_SESSION_LIMIT: Duration = cli::CRASH_CONTAINMENT_TIME_LIMIT;
const DEFAULT_EXPANSION_LIMIT: Duration = cli::CRASH_CONTAINMENT_TIME_LIMIT;
const DEFAULT_VERIFICATION_LIMIT: Duration = cli::CRASH_CONTAINMENT_TIME_LIMIT;
/// Deterministic work budgets for one phase, in the units the tactic budgets
/// are charged (`click::instrumentation::measure_deterministic_work`).
///
/// Calibration (2026-09-26, base `8a223dd2`): the largest session is
/// `examples/arena`'s at 6.5 million units, and the largest expansion and
/// proof-unit verification measured were under half a million units
/// (`examples/arena`, `rbtree-model`, `owned-vector`). The budgets leave over
/// 15x headroom on the session and 100x on one expansion or verification. At
/// the slowest measured rate (about 110,000 units a second under a load
/// average of 18) the crash bound still fires only past what these budgets
/// admit.
const DEFAULT_SESSION_WORK_LIMIT: usize = 100_000_000;
const DEFAULT_EXPANSION_WORK_LIMIT: usize = cli::DEFAULT_EXPANSION_WORK_LIMIT;
const DEFAULT_VERIFICATION_WORK_LIMIT: usize = 50_000_000;
/// The minimum work increase to highlight in a successful audit report.
const DEFAULT_PERFORMANCE_SLACK: usize = 10_000;
const DEFAULT_TIME_LIMIT: Duration = Duration::from_secs(10 * 60);
const RUN_LIMIT_EXHAUSTED: &str = "whole-run time limit exhausted";
const USAGE: &str = "\
usage: click audit [expansion|raise-lower|fact-stability] [OPTIONS] <sidecar.click|example-project|examples-directory|mdtest.md|mdtests-directory|repository-root>

Each audit checks a promise Click makes about every proof in the selected
proof containers, and ends with one headline: how many of the items it
checked fail.

  expansion       every smart tactic expands to a simple proof that verifies
  raise-lower     every fact and goal a proof step holds raises to Surface
                  syntax that lowers back to the same term
  fact-stability  lowering never depends on the facts available

With no audit named, all three run on the same path and the run ends
with their headlines. The lowering audits verify each
container once with their records on, writing `raise-lower.tsv` or
`fact-stability.tsv` under `--records DIR` (default `target/click-audit`).

All three audits take --claim, --keep-going, --time-limit, --start-at and
--max-sites. A lowering audit applies them to whole proof containers: it
always keeps going, has no time limit unless given one, resumes at the
container --start-at names, and counts containers for --max-sites. The
other options below are the expansion audit's.

The expansion audit inventories smart tactics without executing proofs, then audits each
selected site in source order: it expands the site, verifies the rewritten
proof unit in the retained session, reverifies that proof unit through the
normal direct targeted entry point, and checks that the expansion removes
the selected proof search. By default it stops at
the first failure and prints an inclusive --start-at resume command.
Successful progress is concise by default: one row per claim. `--verbose`
includes the phase costs for each claim batch.

A claim whose sites are all selected is expanded once, with every site
together, since expanding one site runs its whole claim, and its rewrite is
cold-verified with proof search disabled inside that claim. Untouched
neighboring claims and required workers are still verified normally. Failure
of that whole-claim expansion fails the audit. A partial selection is captured together in one verification as well;
its fixed-point check covers only the emitted regions, leaving unselected
smart tactics unchanged.

A claim with no smart site whose bare simple tactics the implicit closer
proves is one site of its own, found by verifying its source once during the
inventory, and is audited as a whole claim.

Audit judges the rewritten proof against deterministic verification budgets,
including the work allowances of checked operations. Complete rewrites
also reject monitored discovery inside the selected claim. Original work,
proof size and verification speed are diagnostic. Phase time limits contain
hung runs, and the whole-run time limit stops at a resumable cursor.

defaults:
  --session-work-limit 100000000   one source's smart-site inventory, or its session initialization
  --expansion-work-limit 50000000  one expansion, and the re-expansion check
  --verification-work-limit 50000000
                                   one retained or cold proof-unit verification
  --performance-slack 10000        minimum work increase to highlight (informational)
  --session-time-limit 10m         crash containment for inventory or session initialization
  --expansion-time-limit 10m       crash containment for one expansion
  --verification-time-limit 10m    crash containment for one verification
  --time-limit 10m                 whole-run wall clock; prints a resume command

options:
  --session-work-limit <UNITS>
  --expansion-work-limit <UNITS>
  --verification-work-limit <UNITS>
  --performance-slack <UNITS>
  --slow-site-limit <UNITS>   deprecated alias for --performance-slack
  --session-time-limit <DURATION>
                              (`--discovery-time-limit` is a compatibility alias)
  --expansion-time-limit <DURATION>
  --verification-time-limit <DURATION>
  --time-limit <DURATION>
  --start-at <PATH:LINE:COLUMN>
                              inclusively resume at this source location
  --claim <CLAIM>             audit one claim, by its name or a
                              PATH:LINE[:COLUMN] its clause or proof covers;
                              may be repeated
  --changed-since <REVISION>  audit claims affected since a Git revision
  --verbose                   include phase costs, proof size, and throughput
  --keep-going                continue after failures instead of stopping
  --exclude <PATH>            leave out a proof container, or every one
                              under a directory; may be repeated
  --max-sites <COUNT>         bounded diagnostic run; prints the next cursor
  --jobs <COUNT>              sources audited at once with --keep-going;
                              default: one per core, as available memory
                              allows; a run without --keep-going or with
                              --max-sites audits one at a time";

/// Writes progress to an [`AuditOutput`], as `print!` writes to stdout.
macro_rules! out {
    ($out:expr, $($argument:tt)*) => {
        $out.write(format_args!($($argument)*))
    };
}

/// Writes a progress line to an [`AuditOutput`], as `println!` does.
macro_rules! outln {
    ($out:expr) => {
        $out.write(format_args!("\n"))
    };
    ($out:expr, $($argument:tt)*) => {
        $out.write(format_args!("{}\n", format_args!($($argument)*)))
    };
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Arguments {
    path: PathBuf,
    limits: AuditLimits,
    time_limit: Duration,
    start_at: Option<SourceLocation>,
    claims: Vec<String>,
    changed_since: Option<String>,
    verbose: bool,
    keep_going: bool,
    /// Proof containers, or directories of them, left out of the audit.
    exclude: Vec<PathBuf>,
    max_sites: Option<usize>,
    /// Sources audited at once; `None` picks [`default_audit_jobs`].
    jobs: Option<usize>,
}

/// The bounds on one audit phase: a deterministic work budget, which is the
/// verdict, and a wall-clock bound kept only as crash containment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PhaseLimit {
    work: usize,
    time: Duration,
    /// The whole-run cooperative deadline; never shortens the phase watchdog.
    deadline: Option<Instant>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct AuditLimits {
    session: PhaseLimit,
    expansion: PhaseLimit,
    verification: PhaseLimit,
    /// Minimum expanded-over-original work increase to highlight.
    performance_slack: usize,
}

impl Default for AuditLimits {
    fn default() -> Self {
        Self {
            session: PhaseLimit {
                work: DEFAULT_SESSION_WORK_LIMIT,
                time: DEFAULT_SESSION_LIMIT,
                deadline: None,
            },
            expansion: PhaseLimit {
                work: DEFAULT_EXPANSION_WORK_LIMIT,
                time: DEFAULT_EXPANSION_LIMIT,
                deadline: None,
            },
            verification: PhaseLimit {
                work: DEFAULT_VERIFICATION_WORK_LIMIT,
                time: DEFAULT_VERIFICATION_LIMIT,
                deadline: None,
            },
            performance_slack: DEFAULT_PERFORMANCE_SLACK,
        }
    }
}

impl PhaseLimit {
    /// Attach the whole-run stopping point while retaining the configured
    /// phase crash bound, including when sent to the session worker.
    fn within(self, deadline: Instant) -> Result<Self, String> {
        let limit = Self {
            deadline: Some(self.deadline.map_or(deadline, |outer| outer.min(deadline))),
            ..self
        };
        if limit.deadline_exceeded() {
            Err(RUN_LIMIT_EXHAUSTED.to_string())
        } else {
            Ok(limit)
        }
    }

    fn deadline_exceeded(self) -> bool {
        self.deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
    }
}

/// What one audit phase cost: the deterministic work that judges it, and the
/// wall-clock time reported only as information.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct PhaseCost {
    work: usize,
    elapsed: Duration,
}

impl std::fmt::Display for PhaseCost {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "{} units, {}",
            self.work,
            format_duration(self.elapsed)
        )
    }
}

/// Runs one audit phase under `limit`: its deterministic work is the
/// verdict, and its wall-clock bound only contains a hung run.
fn run_phase<R>(
    label: &str,
    limit: PhaseLimit,
    operation: impl FnOnce() -> Result<R, String>,
) -> Result<(R, PhaseCost), String> {
    if limit.deadline_exceeded() {
        return Err(RUN_LIMIT_EXHAUSTED.to_string());
    }
    let time_limit = limit.time;
    let started = Instant::now();
    let (result, work) = click::instrumentation::measure_deterministic_work(|| {
        let bounds = cli::RunLimits {
            work: limit.work,
            time: time_limit,
        };
        match limit.deadline {
            Some(deadline) => cli::within_run_limits_until(bounds, deadline, operation),
            None => cli::within_run_limits(bounds, operation),
        }
    });
    let elapsed = started.elapsed();
    if limit.deadline_exceeded() {
        return Err(RUN_LIMIT_EXHAUSTED.to_string());
    }
    if elapsed >= time_limit {
        return Err(format!(
            "{label} crossed its {} crash-containment bound after {} ({work} work units); \
             audit judges a phase by its deterministic work, so a run this slow is hung \
             or starved of CPU{}",
            format_duration(time_limit),
            format_duration(elapsed),
            result
                .err()
                .map(|message| format!("\n{message}"))
                .unwrap_or_default()
        ));
    }
    if work > limit.work {
        return Err(format!(
            "{label} spent {work} deterministic work units, over its {}-unit budget \
             (wall clock {}, information only){}",
            limit.work,
            format_duration(elapsed),
            result
                .err()
                .map(|message| format!("\n{message}"))
                .unwrap_or_default()
        ));
    }
    let value = result?;
    Ok((value, PhaseCost { work, elapsed }))
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct SourceLocation {
    path: PathBuf,
    line: usize,
    column: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct AuditSite {
    click_path: PathBuf,
    /// Position in the user-edited container (`.click` or markdown).
    position: SourcePosition,
    /// Position in the extracted Click source used by verification APIs.
    click_position: SourcePosition,
    claim: String,
    /// The claim's printed name, `identity (in owner)`, for progress rows.
    claim_shown: String,
    tactic_name: String,
}

struct ConciseClaimProgress {
    passed: usize,
    total: usize,
}

/// The retained verification session lives on a thread of its own. Its
/// verified environment names states in the kernel's thread-local tables,
/// and every expansion, cold reverification, and re-expansion the audit runs
/// between session checks starts fresh tables on its own thread. Sharing the
/// audit thread let those runs replace the session's tables, so a rewrite
/// could exhaust a tactic budget only in the session. The kernel refuses a
/// session whose tables were replaced; this thread keeps them intact.
struct AuditSessionWorker {
    source: AuditSource,
    requests: Option<mpsc::Sender<SessionRequest>>,
    responses: mpsc::Receiver<Result<SessionResponse, String>>,
    thread: Option<thread::JoinHandle<()>>,
    /// What initializing the session cost.
    initialization: PhaseCost,
    /// With discovery, the source's claims whose verification ran the
    /// implicit closer or an implicit script tail, observed while the
    /// session's own verification ran.
    implicit_claims: Option<BTreeSet<String>>,
}

struct SessionRequest {
    click_source: String,
    position: SourcePosition,
    limit: PhaseLimit,
    expansion_claim: Option<String>,
}

struct SessionResponse {
    cost: PhaseCost,
    expansion: Option<String>,
    implicit_claims: Option<BTreeSet<String>>,
}

/// The memory one source's audit is allowed when choosing how many sources
/// to audit at once.
const AUDIT_JOB_BYTES: u64 = 3 << 30;

/// At least the main thread's usual 8 MiB, so a proof that `click verify`
/// checks on the main thread does not overflow only in the audit session.
const SESSION_THREAD_STACK_BYTES: usize = 64 << 20;

fn verification_worker(name: &str) -> thread::Builder {
    thread::Builder::new()
        .name(name.to_owned())
        .stack_size(SESSION_THREAD_STACK_BYTES)
}

impl AuditSessionWorker {
    fn start(click_path: &Path, limit: PhaseLimit) -> Result<Self, String> {
        Self::start_with(click_path, limit, false)
    }

    /// Starts the session; with `discover`, its one verification also
    /// records which claims the implicit closer ran on, so a source is
    /// verified once for both discovery and auditing.
    fn start_with(click_path: &Path, limit: PhaseLimit, discover: bool) -> Result<Self, String> {
        let source = load_audit_source(click_path)?;
        let session_source = source.clone();
        let (request_sender, request_receiver) = mpsc::channel::<SessionRequest>();
        let (response_sender, response_receiver) = mpsc::channel();
        let thread = verification_worker("click-audit-session")
            .spawn(move || {
                let (session, verified) =
                    match run_phase("verification-session initialization", limit, || {
                        if !discover {
                            return start_session(&session_source).map(|session| (session, None));
                        }
                        let (started, events) =
                            click::instrumentation::collect(|| start_session(&session_source));
                        let (session, verified) = started?;
                        let claims = implicit_claims(events, &session);
                        Ok(((session, verified), Some(claims)))
                    }) {
                        Ok(((session, implicit_claims), cost)) => {
                            if response_sender
                                .send(Ok(SessionResponse {
                                    cost,
                                    expansion: None,
                                    implicit_claims,
                                }))
                                .is_err()
                            {
                                return;
                            }
                            session
                        }
                        Err(message) => {
                            let _ = response_sender.send(Err(message));
                            return;
                        }
                    };
                for request in request_receiver {
                    let result = if let Some(claim) = &request.expansion_claim {
                        run_phase("retained certificate expansion", request.limit, || {
                            expand_verified_function_claim_source_by_label(
                                &session_source.click_source,
                                &verified,
                                claim,
                            )
                            .map_err(|error| error.report())
                        })
                        .map(|(expansion, cost)| SessionResponse {
                            cost,
                            expansion,
                            implicit_claims: None,
                        })
                    } else {
                        verify_in_session(&session, &session_source, &request).map(|cost| {
                            SessionResponse {
                                cost,
                                expansion: None,
                                implicit_claims: None,
                            }
                        })
                    };
                    if response_sender.send(result).is_err() {
                        return;
                    }
                }
            })
            .map_err(|error| format!("failed to start the verification-session thread: {error}"))?;
        let mut worker = Self {
            source,
            requests: Some(request_sender),
            responses: response_receiver,
            thread: Some(thread),
            initialization: PhaseCost::default(),
            implicit_claims: None,
        };
        let initialized = worker.receive("verification-session initialization")?;
        worker.initialization = initialized.cost;
        worker.implicit_claims = initialized.implicit_claims;
        Ok(worker)
    }

    fn verify(
        &mut self,
        click_source: &str,
        position: SourcePosition,
        limit: PhaseLimit,
    ) -> Result<PhaseCost, String> {
        let request = SessionRequest {
            click_source: click_source.to_string(),
            position,
            limit,
            expansion_claim: None,
        };
        self.requests
            .as_ref()
            .ok_or("the verification-session thread has stopped")?
            .send(request)
            .map_err(|_| "the verification-session thread has stopped".to_string())?;
        self.receive("rewritten-sidecar verification")
            .map(|response| response.cost)
    }

    fn expand_original_claim(
        &mut self,
        claim: &str,
        limit: PhaseLimit,
    ) -> Result<Option<(String, PhaseCost)>, String> {
        self.requests
            .as_ref()
            .ok_or("the verification-session thread has stopped")?
            .send(SessionRequest {
                click_source: String::new(),
                position: SourcePosition::new(1, 1),
                limit,
                expansion_claim: Some(claim.to_string()),
            })
            .map_err(|_| "the verification-session thread has stopped".to_string())?;
        let response = self.receive("retained certificate expansion")?;
        Ok(response.expansion.map(|source| (source, response.cost)))
    }

    fn receive(&mut self, label: &str) -> Result<SessionResponse, String> {
        self.responses.recv().unwrap_or_else(|_| {
            Err(format!(
                "the verification-session thread stopped during {label}"
            ))
        })
    }

    fn is_alive(&self) -> bool {
        self.thread
            .as_ref()
            .is_some_and(|thread| !thread.is_finished())
    }
}

impl Drop for AuditSessionWorker {
    fn drop(&mut self) {
        // Closing the request channel ends the session thread's loop.
        self.requests = None;
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

fn start_session(
    source: &AuditSource,
) -> Result<(ProgramVerificationSession, Vec<VerifiedProgramTheorem>), String> {
    let session = match &source.inputs {
        VerificationInput::Bundle(sources) => match &source.project {
            Some(project) => {
                ProgramVerificationSession::new_project(project, &source_refs(sources))
            }
            None => ProgramVerificationSession::new(&source.click_source, &source_refs(sources)),
        },
        VerificationInput::Prepared(imports) => match &source.project {
            Some(project) => ProgramVerificationSession::new_prepared_project(project, imports),
            None => ProgramVerificationSession::new_prepared(&source.click_source, imports),
        },
        VerificationInput::PreparedProgram(import) => match &source.project {
            Some(project) => {
                ProgramVerificationSession::new_program_prepared_project(project, import)
            }
            None => ProgramVerificationSession::new_program_prepared(&source.click_source, import),
        },
    }
    .map_err(|error| error.report())?;
    Ok(session)
}

fn verify_in_session(
    session: &ProgramVerificationSession,
    source: &AuditSource,
    request: &SessionRequest,
) -> Result<PhaseCost, String> {
    let SessionRequest {
        click_source,
        position,
        limit,
        ..
    } = request;
    let verify = || match &source.inputs {
        VerificationInput::Bundle(_) => match &source.project {
            Some(_) => session.verify_at_project(click_source, position.line, position.column),
            None => session.verify_at(click_source, position.line, position.column),
        },
        VerificationInput::Prepared(_) | VerificationInput::PreparedProgram(_) => {
            match &source.project {
                Some(_) => session.verify_at_project(click_source, position.line, position.column),
                None => session.verify_at_prepared(click_source, position.line, position.column),
            }
        }
    };
    let ((), cost) = run_phase("rewritten-sidecar verification", *limit, || {
        verify().map(|_| ()).map_err(|error| error.report())
    })?;
    Ok(cost)
}

/// One of the audits `click audit` runs. Each checks a promise Click makes
/// about every proof: smart tactics expand, facts and goals round-trip
/// through Surface, and lowering does not depend on facts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AuditKind {
    Expansion,
    Lowering(click::instrumentation::LoweringAudit),
}

const ALL_AUDITS: [AuditKind; 3] = [
    AuditKind::Expansion,
    AuditKind::Lowering(click::instrumentation::LoweringAudit::RaiseLower),
    AuditKind::Lowering(click::instrumentation::LoweringAudit::FactStability),
];

impl AuditKind {
    fn parse(name: &str) -> Option<Self> {
        use click::instrumentation::LoweringAudit;
        Some(match name {
            "expansion" => AuditKind::Expansion,
            "raise-lower" => AuditKind::Lowering(LoweringAudit::RaiseLower),
            "fact-stability" => AuditKind::Lowering(LoweringAudit::FactStability),
            _ => return None,
        })
    }
}

/// `expansion.failures.tsv` under `records`: each failing site or container
/// this run, with the command that reproduces it, in the columns the
/// lowering audits' failures files use.
fn write_expansion_failures(records: &Path) -> Result<(), String> {
    let lines = EXPANSION_FAILURES
        .lock()
        .map(|failures| failures.concat())
        .unwrap_or_default();
    fs::create_dir_all(records)
        .map_err(|error| format!("failed to create `{}`: {error}", records.display()))?;
    let path = records.join("expansion.failures.tsv");
    fs::write(&path, &lines)
        .map_err(|error| format!("failed to write `{}`: {error}", path.display()))?;
    if !lines.is_empty() {
        println!(
            "expansion audit: every failure, with its reproduce command, is in {}",
            path.display()
        );
    }
    Ok(())
}

/// What a lowering audit takes: the options all three audits share, applied
/// to whole proof containers.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct LoweringArguments {
    path: PathBuf,
    claims: Vec<String>,
    /// The whole-run wall clock; a lowering audit has none unless given.
    time_limit: Option<Duration>,
    /// The proof container to resume at; its line and column are ignored.
    start_at: Option<SourceLocation>,
    /// At most this many proof containers (`--max-sites`).
    max_containers: Option<usize>,
}

/// The expansion audit's own options, each followed by a value.
const EXPANSION_VALUE_OPTIONS: [&str; 11] = [
    "--session-work-limit",
    "--expansion-work-limit",
    "--verification-work-limit",
    "--performance-slack",
    "--slow-site-limit",
    "--session-time-limit",
    "--discovery-time-limit",
    "--expansion-time-limit",
    "--verification-time-limit",
    "--changed-since",
    "--exclude",
];

/// A lowering audit's arguments: the path and the shared options. With
/// `with_expansion`, the expansion audit runs too and has already checked
/// `raw`, so its own options are passed over; otherwise they are refused.
/// `--keep-going` is accepted and has no effect: a lowering audit always
/// verifies every selected container.
fn lowering_arguments(raw: &[String], with_expansion: bool) -> Result<LoweringArguments, String> {
    let mut path = None;
    let mut parsed = LoweringArguments::default();
    let mut parse_options = true;
    let mut arguments = raw.iter().cloned();
    while let Some(argument) = arguments.next() {
        if parse_options && argument == "--" {
            parse_options = false;
            continue;
        }
        if !parse_options || !argument.starts_with('-') {
            if path.replace(PathBuf::from(argument)).is_some() {
                return Err(USAGE.to_string());
            }
            continue;
        }
        match argument.as_str() {
            "--claim" => {
                let claim = arguments
                    .next()
                    .ok_or_else(|| format!("missing claim after `{argument}`\n{USAGE}"))?;
                if parsed.claims.contains(&claim) {
                    return Err(format!("claim `{claim}` was selected more than once"));
                }
                parsed.claims.push(claim);
            }
            "--keep-going" => {}
            "--time-limit" => {
                parsed.time_limit = Some(parse_next_duration(&mut arguments, &argument)?);
            }
            "--start-at" => {
                if parsed.start_at.is_some() {
                    return Err("`--start-at` may only be supplied once".to_string());
                }
                let source = arguments
                    .next()
                    .ok_or_else(|| format!("missing location after `{argument}`\n{USAGE}"))?;
                parsed.start_at = Some(parse_source_location(&source)?);
            }
            "--max-sites" => {
                parsed.max_containers = Some(parse_next_count(&mut arguments, &argument)?);
            }
            option if with_expansion && EXPANSION_VALUE_OPTIONS.contains(&option) => {
                arguments.next();
            }
            "--verbose" if with_expansion => {}
            option if EXPANSION_VALUE_OPTIONS.contains(&option) || option == "--verbose" => {
                return Err(format!(
                    "`{option}` is an expansion audit option; the lowering audits do not take it\n{USAGE}"
                ));
            }
            _ => return Err(format!("unknown option `{argument}`\n{USAGE}")),
        }
    }
    parsed.path = path.ok_or_else(|| USAGE.to_string())?;
    Ok(parsed)
}

/// Where a lowering audit writes its records unless `--records` says.
const DEFAULT_RECORDS_DIRECTORY: &str = "target/click-audit";

/// The headline the last expansion audit printed, for the run's summary.
static EXPANSION_HEADLINE: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

pub(crate) fn entry_with(arguments: impl IntoIterator<Item = String>) -> Result<(), String> {
    let mut raw = arguments.into_iter().collect::<Vec<_>>();
    if matches!(raw.as_slice(), [argument] if argument == "--help" || argument == "-h") {
        println!("{USAGE}");
        return Ok(());
    }
    let kinds = match raw.first().and_then(|name| AuditKind::parse(name)) {
        Some(kind) => {
            raw.remove(0);
            vec![kind]
        }
        None => ALL_AUDITS.to_vec(),
    };
    // `--records DIR` belongs to the lowering audits; the rest are the
    // expansion audit's options.
    let mut records = PathBuf::from(DEFAULT_RECORDS_DIRECTORY);
    if let Some(index) = raw.iter().position(|argument| argument == "--records") {
        if index + 1 >= raw.len() {
            return Err(format!("missing directory after `--records`\n{USAGE}"));
        }
        records = PathBuf::from(raw.remove(index + 1));
        raw.remove(index);
    }
    if kinds == [AuditKind::Expansion] {
        let result = run_audit(parse_arguments(raw)?);
        write_expansion_failures(&records)?;
        return result;
    }
    let expansion_arguments = if kinds.contains(&AuditKind::Expansion) {
        Some(parse_arguments(raw.clone())?)
    } else {
        None
    };
    let lowering_arguments = lowering_arguments(&raw, expansion_arguments.is_some())?;
    let mut headlines = Vec::new();
    let mut failures = Vec::new();
    for kind in kinds {
        match kind {
            AuditKind::Expansion => {
                let arguments = expansion_arguments.clone().expect("parsed above");
                if let Err(error) = run_audit(arguments) {
                    failures.push(error);
                }
                write_expansion_failures(&records)?;
                if let Some(headline) = EXPANSION_HEADLINE.lock().ok().and_then(|slot| slot.clone())
                {
                    headlines.push(headline);
                }
            }
            AuditKind::Lowering(audit) => {
                let file = records.join(format!("{}.tsv", lowering::name(audit)));
                let report = lowering::run(audit, &lowering_arguments, &file)?;
                println!("{}", report.headline);
                print!("{}", report.failures);
                if !report.unexpected_outcomes.is_empty() {
                    println!(
                        "  {} proof containers did not verify as their expectation says; the gate and the nightly tests own those verdicts (listed in {})",
                        report.unexpected_outcomes.len(),
                        file.with_extension("unexpected.tsv").display()
                    );
                }
                if let Some(resume) = &report.resume {
                    println!("RESUME:\n  {resume}");
                }
                if let Some(stopped) = report.stopped {
                    failures.push(stopped);
                }
                headlines.push(report.headline);
            }
        }
    }
    if headlines.len() > 1 {
        println!("\nAUDITS:");
        for headline in &headlines {
            println!("  {headline}");
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures.join("\n"))
    }
}

fn parse_arguments(arguments: impl IntoIterator<Item = String>) -> Result<Arguments, String> {
    let mut path = None;
    let mut limits = AuditLimits::default();
    let mut time_limit = DEFAULT_TIME_LIMIT;
    let mut start_at = None;
    let mut claims = Vec::new();
    let mut changed_since = None;
    let mut verbose = false;
    let mut keep_going = false;
    let mut exclude = Vec::new();
    let mut max_sites = None;
    let mut jobs = None;
    let mut parse_options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if parse_options && argument == "--" {
            parse_options = false;
            continue;
        }
        if !parse_options {
            if path.replace(PathBuf::from(argument)).is_some() {
                return Err(USAGE.to_string());
            }
            continue;
        }
        match argument.as_str() {
            "--session-time-limit" | "--discovery-time-limit" => {
                limits.session.time = parse_next_duration(&mut arguments, &argument)?;
            }
            "--expansion-time-limit" => {
                limits.expansion.time = parse_next_duration(&mut arguments, &argument)?;
            }
            "--verification-time-limit" => {
                limits.verification.time = parse_next_duration(&mut arguments, &argument)?;
            }
            "--session-work-limit" => {
                limits.session.work = parse_next_work_units(&mut arguments, &argument)?;
            }
            "--expansion-work-limit" => {
                limits.expansion.work = parse_next_work_units(&mut arguments, &argument)?;
            }
            "--verification-work-limit" => {
                limits.verification.work = parse_next_work_units(&mut arguments, &argument)?;
            }
            "--performance-slack" | "--slow-site-limit" => {
                limits.performance_slack = parse_next_work_units(&mut arguments, &argument)?;
            }
            "--time-limit" => {
                time_limit = parse_next_duration(&mut arguments, &argument)?;
            }
            "--start-at" => {
                if start_at.is_some() {
                    return Err("`--start-at` may only be supplied once".to_string());
                }
                let source = arguments
                    .next()
                    .ok_or_else(|| format!("missing location after `{argument}`\n{USAGE}"))?;
                start_at = Some(parse_source_location(&source)?);
            }
            "--claim" => {
                let claim = arguments
                    .next()
                    .ok_or_else(|| format!("missing claim after `{argument}`\n{USAGE}"))?;
                if claims.contains(&claim) {
                    return Err(format!("claim `{claim}` was selected more than once"));
                }
                claims.push(claim);
            }
            "--changed-since" => {
                if changed_since.is_some() {
                    return Err("`--changed-since` may only be supplied once".to_string());
                }
                changed_since = Some(
                    arguments
                        .next()
                        .ok_or_else(|| format!("missing revision after `{argument}`\n{USAGE}"))?,
                );
            }
            "--verbose" => verbose = true,
            "--keep-going" => keep_going = true,
            "--exclude" => {
                let excluded = arguments
                    .next()
                    .ok_or_else(|| format!("missing path after `{argument}`\n{USAGE}"))?;
                exclude.push(PathBuf::from(excluded));
            }
            "--max-sites" => {
                max_sites = Some(parse_next_count(&mut arguments, &argument)?);
            }
            "--jobs" => {
                jobs = Some(parse_next_count(&mut arguments, &argument)?);
            }
            _ if argument.starts_with('-') => {
                return Err(format!("unknown option `{argument}`\n{USAGE}"));
            }
            _ if path.is_none() => path = Some(PathBuf::from(argument)),
            _ => return Err(USAGE.to_string()),
        }
    }
    Ok(Arguments {
        path: path.ok_or_else(|| USAGE.to_string())?,
        limits,
        time_limit,
        start_at,
        claims,
        changed_since,
        verbose,
        keep_going,
        exclude,
        max_sites,
        jobs,
    })
}

fn parse_source_location(source: &str) -> Result<SourceLocation, String> {
    let (path, line, column) = cli::parse_source_location(source)?;
    Ok(SourceLocation { path, line, column })
}

fn parse_next_duration(
    arguments: &mut impl Iterator<Item = String>,
    option: &str,
) -> Result<Duration, String> {
    let source = arguments
        .next()
        .ok_or_else(|| format!("missing duration after `{option}`\n{USAGE}"))?;
    parse_duration(&source)
}

fn parse_next_count(
    arguments: &mut impl Iterator<Item = String>,
    option: &str,
) -> Result<usize, String> {
    let source = arguments
        .next()
        .ok_or_else(|| format!("missing count after `{option}`\n{USAGE}"))?;
    let count = source
        .parse::<usize>()
        .map_err(|_| format!("invalid site count `{source}`"))?;
    if count == 0 {
        return Err("site count must be greater than zero".to_string());
    }
    Ok(count)
}

fn parse_next_work_units(
    arguments: &mut impl Iterator<Item = String>,
    option: &str,
) -> Result<usize, String> {
    let source = arguments
        .next()
        .ok_or_else(|| format!("missing work-unit count after `{option}`\n{USAGE}"))?;
    parse_work_units(&source).map_err(|message| format!("`{option}`: {message}"))
}

/// Parses a deterministic work-unit count; `_` may group digits.
fn parse_work_units(source: &str) -> Result<usize, String> {
    let digits = source.trim().replace('_', "");
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(format!(
            "invalid work-unit count `{source}`; audit budgets and the performance slack count \
             deterministic work units, not time (for example `100000` or `2_000_000`)"
        ));
    }
    digits
        .parse::<usize>()
        .map_err(|_| format!("work-unit count `{source}` is too large"))
}

struct AuditInventory {
    /// The sources to visit, in path order.
    files: Vec<AuditFile>,
    claims: Vec<AuditClaim>,
    changed: Option<ChangedScope>,
    /// Sources whose smart sites could not be inventoried.
    discovery_failures: Vec<String>,
}

struct AuditFile {
    path: PathBuf,
    /// Its smart sites, in source order.
    smart: Vec<AuditSite>,
    /// Whether its session's verification also finds the claims the
    /// implicit closer proves with no smart site.
    discover: bool,
}

/// Inventories every source's smart sites without executing a proof. The
/// claims the implicit closer proves are found as each source's session
/// verifies it, so a source is verified once.
fn prepare_audit(arguments: &Arguments, deadline: Instant) -> Result<AuditInventory, String> {
    let sources = without_excluded(audit_targets(&arguments.path)?, &arguments.exclude)?;
    println!("INVENTORY");
    let inventory_limit = arguments.limits.session.within(deadline)?;
    // Each source is inventoried under its own session budget, as its
    // session is initialized under one; the whole run is bounded by time.
    let mut ready = Vec::new();
    let mut sites = Vec::new();
    let mut discovery_failures = Vec::new();
    for path in sources {
        let inventory = run_phase("smart-site inventory", inventory_limit, || {
            // Negative fixtures must be skipped before preparing inputs.
            if is_expected_failure_mdtest(&path)? {
                return Ok(None);
            }
            let source = load_audit_source(&path)?;
            let runtime = match &source.project {
                Some(project) => click::surface::selected_project_thread_runtime(project),
                None => click::surface::selected_thread_runtime(&source.click_source),
            }
            .map_err(|error| error.report())?;
            if let Some(assumption) = runtime.assumption() {
                println!("  {} runtime assumption: {assumption}", path.display());
            }
            inventory_sites(std::slice::from_ref(&path)).map(Some)
        });
        match inventory {
            Ok((Some(source_sites), _)) => {
                sites.extend(source_sites);
                ready.push(path);
            }
            Ok((None, _)) => {}
            Err(message) => {
                if inventory_limit.deadline_exceeded() {
                    return Err(RUN_LIMIT_EXHAUSTED.to_string());
                }
                let failure = format!("{}: {message}", path.display());
                if !arguments.keep_going {
                    return Err(failure);
                }
                println!("  smart-site inventory FAILED: {failure}");
                record_audit_failure(&path.display().to_string(), &message);
                discovery_failures.push(failure);
            }
        }
    }
    let sources = ready;
    let inventory_claims = sites
        .iter()
        .map(|site| (site.click_path.clone(), site.claim.clone()))
        .collect::<BTreeSet<_>>()
        .len();
    println!(
        "  {} unique smart source sites in {inventory_claims} claims",
        sites.len()
    );
    let claims = resolve_audit_claims(&sources, &arguments.claims)?;
    check_claim_sites(&sites, &claims, false)?;
    // A claim the implicit closer proves without a smart site is found by
    // verifying its source; a run naming claims by location reads only theirs.
    let discovery_sources = if !claims.is_empty() && claims.iter().all(|claim| claim.path.is_some())
    {
        claims
            .iter()
            .filter_map(|claim| claim.path.clone())
            .collect::<BTreeSet<_>>()
    } else {
        sources.iter().cloned().collect()
    };
    let changed = match (&arguments.changed_since, sources.first()) {
        (Some(revision), Some(first)) => Some(ChangedScope::new(first, revision)?),
        _ => None,
    };
    let mut smart_by_path = BTreeMap::<PathBuf, Vec<AuditSite>>::new();
    for site in sites {
        smart_by_path
            .entry(site.click_path.clone())
            .or_default()
            .push(site);
    }
    let files = sources
        .into_iter()
        .filter_map(|path| {
            let smart = smart_by_path.remove(&path).unwrap_or_default();
            let discover = discovery_sources.contains(&path);
            (discover || !smart.is_empty()).then_some(AuditFile {
                path,
                smart,
                discover,
            })
        })
        .collect::<Vec<_>>();
    println!(
        "  {} sources to verify; each finds its implicit-closer claims as it is verified",
        files.len()
    );
    Ok(AuditInventory {
        files,
        claims,
        changed,
        discovery_failures,
    })
}

/// The sites of one source that `--claim`, `--changed-since` and
/// `--start-at` select, in that order.
fn select_file_sites(
    inventory: &AuditInventory,
    path: &Path,
    sites: Vec<AuditSite>,
    start_at: Option<&SourceLocation>,
) -> Result<Vec<AuditSite>, String> {
    let mut selected = if inventory.claims.is_empty() {
        sites
    } else {
        sites
            .into_iter()
            .filter(|site| inventory.claims.iter().any(|claim| claim.selects(site)))
            .collect()
    };
    if let Some(scope) = &inventory.changed {
        selected = scope.select(path, selected)?;
    }
    let first = first_site_at_or_after(&selected, start_at);
    selected.drain(..first);
    Ok(selected)
}

/// One source, opened for auditing.
struct OpenedFile {
    /// Every site of the source: its smart sites and, when discovered, the
    /// claims the implicit closer proves with no smart site.
    sites: Vec<AuditSite>,
    /// The sites this run audits.
    selected: Vec<AuditSite>,
    /// The session that verified it, kept when a site is selected.
    worker: Option<AuditSessionWorker>,
    /// Implicit-closer claims whose source position could not be read.
    failures: Vec<String>,
    /// Why its verification failed.
    failed: Option<String>,
}

/// Verifies one source in its audit session, once, and finds its sites. A
/// source neither discovered nor holding a selected smart site is not
/// verified.
fn open_audit_file(
    inventory: &AuditInventory,
    file: &AuditFile,
    start_at: Option<&SourceLocation>,
    limit: PhaseLimit,
    keep_going: bool,
) -> Result<OpenedFile, String> {
    let selected_smart = || select_file_sites(inventory, &file.path, file.smart.clone(), start_at);
    if !file.discover {
        let selected = selected_smart()?;
        if selected.is_empty() {
            return Ok(OpenedFile {
                sites: file.smart.clone(),
                selected,
                worker: None,
                failures: Vec::new(),
                failed: None,
            });
        }
        return Ok(match AuditSessionWorker::start(&file.path, limit) {
            Ok(worker) => OpenedFile {
                sites: file.smart.clone(),
                selected,
                worker: Some(worker),
                failures: Vec::new(),
                failed: None,
            },
            Err(message) => OpenedFile {
                sites: file.smart.clone(),
                selected,
                worker: None,
                failures: Vec::new(),
                failed: Some(message),
            },
        });
    }
    let mut worker = match AuditSessionWorker::start_with(&file.path, limit, true) {
        Ok(worker) => worker,
        Err(message) => {
            return Ok(OpenedFile {
                sites: file.smart.clone(),
                selected: selected_smart()?,
                worker: None,
                failures: Vec::new(),
                failed: Some(message),
            });
        }
    };
    let claims = worker.implicit_claims.take().unwrap_or_default();
    let (implicit, failures) =
        implicit_sites(&file.path, &worker.source, claims, &file.smart, keep_going)?;
    let mut sites = file.smart.clone();
    sites.extend(implicit);
    sites.sort_by_key(|site| (site.position.line, site.position.column));
    let selected = select_file_sites(inventory, &file.path, sites.clone(), start_at)?;
    Ok(OpenedFile {
        sites,
        worker: (!selected.is_empty()).then_some(worker),
        selected,
        failures,
        failed: None,
    })
}

/// Where a run resumes at the start of `path`: the user's cursor when it is
/// in that file, otherwise its first line.
fn file_start(path: &Path, start_at: Option<&SourceLocation>) -> SourceLocation {
    match start_at {
        Some(start) if start.path == path => start.clone(),
        _ => SourceLocation {
            path: path.to_path_buf(),
            line: 1,
            column: 1,
        },
    }
}

/// The sites every source selects and the failures discovering them
/// reports, opening each source as an audit does, without auditing.
#[cfg(test)]
fn discover_audit_sites(
    arguments: &Arguments,
    deadline: Instant,
) -> Result<(Vec<AuditSite>, Vec<String>), String> {
    let inventory = prepare_audit(arguments, deadline)?;
    let mut sites = Vec::new();
    let mut failures = inventory.discovery_failures.clone();
    for file in &inventory.files {
        let limit = arguments.limits.session.within(deadline)?;
        let opened = open_audit_file(&inventory, file, None, limit, arguments.keep_going)?;
        failures.extend(opened.failures);
        if let Some(message) = opened.failed
            && file.smart.is_empty()
        {
            failures.push(format!("{}: {message}", file.path.display()));
        }
        sites.extend(opened.selected);
    }
    Ok((sites, failures))
}

/// Counts shared by every source of one run.
#[derive(Default)]
struct AuditCounts {
    audited_sites: usize,
    site_failures: usize,
    claim_failures: usize,
    session_failures: usize,
    attempted_sites: usize,
}

/// How auditing one source's selected sites ended.
struct FileAudit {
    /// The run stops here: out of time, at the site cap, or at a failure
    /// without `--keep-going`.
    stopped: bool,
    out_of_time: bool,
    /// The first selected site not audited.
    resume: Option<AuditSite>,
}

/// What one source contributed to the run.
#[derive(Default)]
struct FileOutcome {
    /// Its sites selected for auditing.
    discovered: usize,
    /// Every site of it, kept only to check `--claim`.
    claim_sites: Vec<AuditSite>,
    /// Set when the run stops at this source: whether the run bound
    /// stopped it, and where to resume; `None` resumes at the next source.
    stop: Option<(bool, Option<SourceLocation>)>,
}

/// Opens one source, checks the `--claim` selections it settles, and audits
/// its selected sites, adding to `counts` and writing its progress to `out`.
#[allow(clippy::too_many_arguments)]
fn audit_file(
    arguments: &Arguments,
    inventory: &AuditInventory,
    file: &AuditFile,
    (index, total): (usize, usize),
    start_at: Option<&SourceLocation>,
    deadline: Instant,
    counts: &mut AuditCounts,
    out: &mut AuditOutput,
) -> Result<FileOutcome, String> {
    let mut outcome = FileOutcome::default();
    let stop_here = || Some((true, Some(file_start(&file.path, start_at))));
    out!(
        out,
        "SESSION [{}/{total}] {} ... ",
        index + 1,
        file.path.display()
    );
    let Ok(session_limit) = arguments.limits.session.within(deadline) else {
        outln!(out, "STOPPED ({RUN_LIMIT_EXHAUSTED})");
        outcome.stop = stop_here();
        return Ok(outcome);
    };
    let opened = match open_audit_file(
        inventory,
        file,
        start_at,
        session_limit,
        arguments.keep_going,
    ) {
        Ok(opened) => opened,
        Err(message) => {
            outln!(out, "FAIL");
            return Err(message);
        }
    };
    if !inventory.claims.is_empty() {
        outcome.claim_sites = opened.sites.clone();
        if opened.failed.is_none() {
            // A claim named by location is settled once its file's session
            // has found its sites.
            let located = inventory
                .claims
                .iter()
                .filter(|claim| claim.path.as_ref() == Some(&file.path))
                .cloned()
                .collect::<Vec<_>>();
            if let Err(message) = check_claim_sites(&opened.sites, &located, true) {
                outln!(out, "FAIL");
                return Err(message);
            }
        }
    }
    if let Some(message) = opened.failed {
        if Instant::now() >= deadline {
            outln!(out, "STOPPED");
            outln!(out, "    {RUN_LIMIT_EXHAUSTED}");
            outcome.stop = stop_here();
            return Ok(outcome);
        }
        if let Some(site) = opened.selected.first() {
            outln!(out, "FAIL");
            outln!(out, "    {}", message.replace('\n', "\n    "));
            print_resume(out, arguments, site);
            record_audit_failure(&file.path.display().to_string(), &message);
            counts.session_failures += 1;
            if !arguments.keep_going {
                outcome.stop = Some((false, None));
            }
        } else if file.smart.is_empty() {
            // A source with no smart site is checked only by discovery.
            outln!(out, "FAIL");
            outln!(out, "    {}", message.replace('\n', "\n    "));
            record_audit_failure(&file.path.display().to_string(), &message);
            counts.session_failures += 1;
        } else {
            outln!(out, "not verified; none of its sites is selected");
        }
        return Ok(outcome);
    }
    match &opened.worker {
        Some(worker) => outln!(
            out,
            "ready ({}; {} sites)",
            worker.initialization,
            opened.selected.len()
        ),
        None => outln!(out, "verified; none of its sites is selected"),
    }
    for failure in &opened.failures {
        outln!(out, "  implicit-solve discovery FAILED: {failure}");
        let (path, message) = failure.split_once(": ").unwrap_or((failure, failure));
        record_audit_failure(path, message);
        counts.session_failures += 1;
    }
    let Some(worker) = opened.worker else {
        return Ok(outcome);
    };
    outcome.discovered = opened.selected.len();
    let audit = audit_file_sites(
        arguments,
        &opened.selected,
        &opened.sites,
        worker,
        deadline,
        counts,
        out,
    )?;
    if audit.stopped {
        outcome.stop = Some((audit.out_of_time, audit.resume.as_ref().map(site_location)));
    }
    Ok(outcome)
}

/// How many sources to audit at once: one per available core, but no more
/// than the memory available now holds at [`AUDIT_JOB_BYTES`] each.
fn default_audit_jobs() -> usize {
    let cores = thread::available_parallelism().map_or(1, usize::from);
    let available = fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|meminfo| {
            meminfo.lines().find_map(|line| {
                let kilobytes = line.strip_prefix("MemAvailable:")?;
                kilobytes
                    .trim()
                    .trim_end_matches("kB")
                    .trim()
                    .parse::<u64>()
                    .ok()
            })
        })
        .map(|kilobytes| kilobytes * 1024);
    let by_memory = available.map_or(1, |bytes| (bytes / AUDIT_JOB_BYTES).max(1) as usize);
    cores.min(by_memory).max(1)
}

fn run_audit(arguments: Arguments) -> Result<(), String> {
    let started = Instant::now();
    let deadline = started + arguments.time_limit;
    let inventory = prepare_audit(&arguments, deadline);
    if Instant::now() >= deadline {
        // Before inventory finishes there is no safe site cursor to invent.
        // Keep the user's cursor, or the first source's start if it is known.
        let resume_at = arguments.start_at.clone().or_else(|| {
            inventory
                .as_ref()
                .ok()
                .and_then(|inventory| inventory.files.first())
                .map(|file| file_start(&file.path, None))
        });
        println!("\nSUMMARY: 0 sites passed; audit preparation stopped");
        println!("RESUME:");
        println!("  {}", resume_command(&arguments, resume_at.as_ref()));
        let _ = std::io::stdout().flush();
        return Err(format!(
            "audit stopped at its {} wall-clock run bound before auditing any sites \
             ({RUN_LIMIT_EXHAUSTED}); resume with the command above",
            format_duration(arguments.time_limit),
        ));
    }
    let inventory = inventory?;

    let start_at = arguments
        .start_at
        .as_ref()
        .map(canonicalize_location)
        .transpose()?;
    if let Some(start_at) = &start_at
        && !inventory
            .files
            .iter()
            .any(|file| file.path == start_at.path)
    {
        return Err(format!(
            "`--start-at` path `{}` has no smart tactic sites in `{}`",
            start_at.path.display(),
            arguments.path.display()
        ));
    }
    let files = inventory
        .files
        .iter()
        .filter(|file| {
            start_at
                .as_ref()
                .is_none_or(|start| file.path >= start.path)
        })
        .collect::<Vec<_>>();
    // A site cap or a stop at the first failure needs one cursor through
    // the sources in order.
    let jobs = if arguments.max_sites.is_some() || !arguments.keep_going {
        1
    } else {
        arguments.jobs.unwrap_or_else(default_audit_jobs)
    }
    .clamp(1, files.len().max(1));

    let limits = &arguments.limits;
    println!(
        "\nClick expansion audit (work budgets: session {}, expansion {}, verification {}, \
         work increase reporting slack {} units; crash bounds: session {}, expansion {}, verification {}; \
         run limit {}; {jobs} {})",
        limits.session.work,
        limits.expansion.work,
        limits.verification.work,
        limits.performance_slack,
        format_duration(limits.session.time),
        format_duration(limits.expansion.time),
        format_duration(limits.verification.time),
        format_duration(arguments.time_limit),
        if jobs == 1 { "job" } else { "jobs" },
    );

    let mut run = RunState {
        counts: AuditCounts {
            session_failures: inventory.discovery_failures.len(),
            ..AuditCounts::default()
        },
        ..RunState::default()
    };
    if jobs == 1 {
        let mut out = AuditOutput::stdout();
        for (index, file) in files.iter().enumerate() {
            let capped = arguments
                .max_sites
                .is_some_and(|limit| run.counts.attempted_sites == limit);
            if capped || Instant::now() >= deadline {
                run.stop(
                    index,
                    !capped,
                    Some(file_start(&file.path, start_at.as_ref())),
                );
                break;
            }
            let outcome = audit_file(
                &arguments,
                &inventory,
                file,
                (index, files.len()),
                start_at.as_ref(),
                deadline,
                &mut run.counts,
                &mut out,
            )?;
            if let Some((out_of_time, resume)) = run.add(&inventory, index, outcome)? {
                let resume = resume.or_else(|| {
                    files
                        .get(index + 1)
                        .map(|next| file_start(&next.path, start_at.as_ref()))
                });
                run.stop(index, out_of_time, resume);
                break;
            }
        }
    } else {
        let shared = std::sync::Mutex::new((run, 0_usize));
        let indices = (0..files.len()).collect::<Vec<_>>();
        // A source worker cold-verifies the original proof itself. It
        // needs the same verification setup as the rewritten proof.
        let worker = || verification_worker("click-audit-source");
        let failures = cli::run_parallel_with_worker(&indices, jobs, worker, |&index| {
            let file = files[index];
            if Instant::now() >= deadline {
                shared
                    .lock()
                    .map_err(|_| "an audit worker panicked".to_string())?
                    .0
                    .stop(index, true, Some(file_start(&file.path, start_at.as_ref())));
                return Ok(());
            }
            let mut out = AuditOutput::buffered();
            let mut counts = AuditCounts::default();
            let outcome = audit_file(
                &arguments,
                &inventory,
                file,
                (index, files.len()),
                start_at.as_ref(),
                deadline,
                &mut counts,
                &mut out,
            );
            let mut shared = shared
                .lock()
                .map_err(|_| "an audit worker panicked".to_string())?;
            let (run, completed) = &mut *shared;
            *completed += 1;
            print!("{}", out.buffer.unwrap_or_default());
            println!(
                "DONE [{}/{}] {} ({:.0?} elapsed)",
                completed,
                files.len(),
                file.path.display(),
                started.elapsed()
            );
            let _ = std::io::stdout().flush();
            run.counts.add(&counts);
            if let Some((out_of_time, resume)) = run.add(&inventory, index, outcome?)? {
                run.stop(index, out_of_time, resume);
            }
            Ok(())
        });
        let (parallel_run, _) = shared
            .into_inner()
            .map_err(|_| "an audit worker panicked".to_string())?;
        run = parallel_run;
        if let Some((_, message)) = failures.into_iter().next() {
            return Err(message);
        }
    }
    let RunState {
        counts,
        discovered_sites,
        claim_sites,
        stopped_at,
        out_of_time,
        resume_at,
    } = run;
    if stopped_at.is_none() {
        check_claim_sites(&claim_sites, &inventory.claims, true)?;
        if start_at.is_some() && discovered_sites == 0 {
            return Err("`--start-at` is after the final smart tactic site".to_string());
        }
    }

    let AuditCounts {
        audited_sites,
        site_failures,
        claim_failures,
        session_failures,
        attempted_sites,
    } = counts;
    println!(
        "\nSUMMARY: {audited_sites} sites passed; {site_failures} site failures; \
         {claim_failures} claim failures; {session_failures} session failures; {discovered_sites} sites discovered{}",
        if arguments.max_sites.is_some() {
            " (bounded run)"
        } else {
            ""
        }
    );
    let failures = site_failures + claim_failures + session_failures;
    let checked_sites = audited_sites + site_failures;
    let headline = format!(
        "expansion audit: {site_failures} site failures in {checked_sites} checked sites; \
         {claim_failures} claim failures; {session_failures} session failures{}",
        if out_of_time {
            " (stopped at the run bound)"
        } else {
            ""
        }
    );
    println!("{headline}");
    if let Ok(mut slot) = EXPANSION_HEADLINE.lock() {
        *slot = Some(headline);
    }
    let print_resume_at = |location: &SourceLocation| {
        println!();
        println!("RESUME:");
        println!("  {}", resume_command(&arguments, Some(location)));
        let _ = std::io::stdout().flush();
    };
    if out_of_time {
        if let Some(location) = &resume_at {
            print_resume_at(location);
        }
        return Err(format!(
            "audit stopped at its {} wall-clock run bound after {} of {} discovered sites{}; \
             this bound paces a long audit and is not a verdict about any proof, so resume \
             with the command above",
            format_duration(arguments.time_limit),
            attempted_sites,
            discovered_sites,
            if failures == 0 {
                String::new()
            } else {
                format!("; {failures} check(s) failed")
            }
        ));
    }
    if failures == 0 {
        if let Some(location) = &resume_at {
            print_resume_at(location);
        }
        Ok(())
    } else {
        Err(format!("{failures} expansion audit check(s) failed"))
    }
}

/// What the sources audited so far add up to.
#[derive(Default)]
struct RunState {
    counts: AuditCounts,
    discovered_sites: usize,
    /// Every site of the visited sources, to check `--claim` once discovery
    /// has found the claims the implicit closer alone proves.
    claim_sites: Vec<AuditSite>,
    /// The earliest source, in path order, at which the run stopped.
    stopped_at: Option<usize>,
    out_of_time: bool,
    /// Where a stopped run resumes.
    resume_at: Option<SourceLocation>,
}

impl RunState {
    /// Adds one source's outcome; returns how the run stops there, if it
    /// does. A claim named by label is reported as soon as a second file
    /// holds it.
    #[allow(clippy::type_complexity)]
    fn add(
        &mut self,
        inventory: &AuditInventory,
        _index: usize,
        outcome: FileOutcome,
    ) -> Result<Option<(bool, Option<SourceLocation>)>, String> {
        self.discovered_sites += outcome.discovered;
        if !outcome.claim_sites.is_empty() {
            self.claim_sites.extend(outcome.claim_sites);
            check_claim_sites(&self.claim_sites, &inventory.claims, false)?;
        }
        Ok(outcome.stop)
    }

    /// Records a stop at source `index`. Sources finish out of order in
    /// parallel, so the run resumes at the earliest one that stopped.
    fn stop(&mut self, index: usize, out_of_time: bool, resume: Option<SourceLocation>) {
        self.out_of_time |= out_of_time;
        if self.stopped_at.is_none_or(|earliest| index < earliest) {
            self.stopped_at = Some(index);
            self.resume_at = resume;
        }
    }
}

impl AuditCounts {
    fn add(&mut self, other: &AuditCounts) {
        self.audited_sites += other.audited_sites;
        self.site_failures += other.site_failures;
        self.claim_failures += other.claim_failures;
        self.session_failures += other.session_failures;
        self.attempted_sites += other.attempted_sites;
    }
}

/// Audits one source's selected sites with the session that verified it.
fn audit_file_sites(
    arguments: &Arguments,
    selected: &[AuditSite],
    sites: &[AuditSite],
    worker: AuditSessionWorker,
    deadline: Instant,
    counts: &mut AuditCounts,
    out: &mut AuditOutput,
) -> Result<FileAudit, String> {
    let mut selected_claim_counts = BTreeMap::new();
    let mut selected_claim_order = BTreeMap::new();
    for site in selected {
        let key = site.claim.clone();
        let next = selected_claim_order.len() + 1;
        selected_claim_order.entry(key.clone()).or_insert(next);
        *selected_claim_counts.entry(key).or_default() += 1;
    }
    // Every site of each claim, to tell a wholly selected claim from one a
    // cursor or a change selection covers in part.
    let mut inventoried_claim_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for site in sites {
        *inventoried_claim_counts.entry(&site.claim).or_default() += 1;
    }
    let mut worker = Some(worker);
    let mut cursor = 0;
    let mut out_of_time = false;
    let mut stopped = false;
    let mut cold_reverified_claims = BTreeSet::new();
    let mut concise_progress: Option<ConciseClaimProgress> = None;
    // Sites of the current claim whose rewrites await its one verification:
    // each site's position in `selected` and its rewritten container.
    let mut pending: Vec<(usize, String)> = Vec::new();

    while cursor < selected.len() {
        if arguments
            .max_sites
            .is_some_and(|limit| counts.attempted_sites == limit)
        {
            stopped = true;
            break;
        }
        if Instant::now() >= deadline {
            out_of_time = true;
            break;
        }
        let site = &selected[cursor];
        if worker.as_ref().is_none_or(|current| !current.is_alive()) {
            // The session ended with a crash bound; start it again.
            worker = None;
            out!(out, "SESSION {} ... ", site.click_path.display());
            let session_limit = match arguments.limits.session.within(deadline) {
                Ok(limit) => limit,
                Err(_) => {
                    outln!(out, "STOPPED ({RUN_LIMIT_EXHAUSTED})");
                    out_of_time = true;
                    break;
                }
            };
            match AuditSessionWorker::start(&site.click_path, session_limit) {
                Ok(new_worker) => {
                    outln!(out, "ready ({})", new_worker.initialization);
                    worker = Some(new_worker);
                }
                Err(message) => {
                    if Instant::now() >= deadline {
                        outln!(out, "STOPPED");
                        outln!(out, "    {RUN_LIMIT_EXHAUSTED}");
                        out_of_time = true;
                        break;
                    }
                    outln!(out, "FAIL");
                    outln!(out, "    {}", message.replace('\n', "\n    "));
                    print_resume(out, arguments, site);
                    record_audit_failure(&site.click_path.display().to_string(), &message);
                    counts.session_failures += 1;
                    if !arguments.keep_going {
                        stopped = true;
                        break;
                    }
                    cursor = selected.len();
                    continue;
                }
            }
        }

        // Every selected slice of a claim shares one capture and one rewrite
        // check. A cap limits the slice before either expansion route runs.
        let claim_key = site.claim.clone();
        let claim_sites = selected[cursor..]
            .iter()
            .take_while(|next| next.claim == site.claim)
            .count();
        let at_claim_start = pending.is_empty()
            && cursor
                .checked_sub(1)
                .and_then(|previous| selected.get(previous))
                .is_none_or(|previous| previous.claim != site.claim);
        let claim_sites = claim_sites.min(arguments.max_sites.map_or(usize::MAX, |limit| {
            limit.saturating_sub(counts.attempted_sites)
        }));
        let whole_claim = inventoried_claim_counts.get(claim_key.as_str()) == Some(&claim_sites);
        if at_claim_start {
            out!(
                out,
                "CLAIM [{}/{}] {}  {} ({claim_sites} sites) ... ",
                selected_claim_order[&claim_key],
                selected_claim_order.len(),
                site.click_path.display(),
                site.claim_shown,
            );
            let current = worker
                .as_mut()
                .expect("the selected sidecar session was initialized");
            let audit = if whole_claim {
                audit_claim_rewrite(
                    site,
                    current,
                    &arguments.limits,
                    deadline,
                    arguments.verbose,
                )
            } else {
                audit_selected_claim_rewrite(
                    &selected[cursor..cursor + claim_sites],
                    current,
                    &arguments.limits,
                    deadline,
                    arguments.verbose,
                )
            };
            if Instant::now() >= deadline {
                outln!(out, "STOPPED");
                outln!(out, "    {RUN_LIMIT_EXHAUSTED}");
                out_of_time = true;
                break;
            }
            match audit {
                Ok(costs) => {
                    if arguments.verbose {
                        outln!(out, "ok ({claim_sites} sites together: {})", costs.detail);
                    } else {
                        outln!(out, "ok ({claim_sites} sites)");
                    }
                    if let Some(note) = costs.work_increase {
                        outln!(out, "    {note}");
                    }
                    cold_reverified_claims.insert(claim_key);
                    counts.attempted_sites += claim_sites;
                    counts.audited_sites += claim_sites;
                    cursor += claim_sites;
                    continue;
                }
                Err(message) => {
                    if message == RUN_LIMIT_EXHAUSTED {
                        outln!(out, "STOPPED");
                        outln!(out, "    {RUN_LIMIT_EXHAUSTED}");
                        out_of_time = true;
                        break;
                    }
                    outln!(out, "FAIL");
                    outln!(out, "    {}", message.replace('\n', "\n    "));
                    outln!(out, "REPRODUCE:");
                    outln!(
                        out,
                        "  {}",
                        reproduce_claim_command(arguments, site, whole_claim, claim_sites)
                    );
                    print_resume(out, arguments, site);
                    record_audit_failure(&format_location(&site_location(site)), &message);
                    counts.claim_failures += 1;
                    counts.attempted_sites += claim_sites;
                    if !arguments.keep_going {
                        stopped = true;
                        break;
                    }
                    cursor += claim_sites;
                    continue;
                }
            }
        }

        counts.attempted_sites += 1;
        let label = format_location(&site_location(site));
        if arguments.verbose {
            out!(
                out,
                "[{}/{}] {label}  {} ({}) ... ",
                cursor + 1,
                selected.len(),
                site.claim,
                site.tactic_name,
            );
        } else if concise_progress.is_none() {
            out!(
                out,
                "CLAIM [{}/{}] {}  {} ({} sites) ... ",
                selected_claim_order[&site.claim],
                selected_claim_order.len(),
                site.click_path.display(),
                site.claim_shown,
                selected_claim_counts[&site.claim],
            );
            concise_progress = Some(ConciseClaimProgress {
                passed: 0,
                total: selected_claim_counts[&site.claim],
            });
        }
        let current = worker
            .as_mut()
            .expect("the selected sidecar session was initialized");
        let cold_reverify = cold_reverified_claims.insert(site.claim.clone());
        let next_is_same_claim = selected
            .get(cursor + 1)
            .is_some_and(|next| next.claim == site.claim);
        let capped = arguments
            .max_sites
            .is_some_and(|limit| counts.attempted_sites == limit);
        let mut stop = false;
        match audit_site_rewrite(site, current, &arguments.limits, cold_reverify, deadline) {
            Ok(rewrite) => {
                if arguments.verbose {
                    outln!(out, "{}", render_site_rewrite(&rewrite));
                }
                pending.push((cursor, rewrite.expanded));
            }
            Err(message) => {
                if Instant::now() >= deadline || message == RUN_LIMIT_EXHAUSTED {
                    outln!(out, "STOPPED");
                    outln!(out, "    {RUN_LIMIT_EXHAUSTED}");
                    out_of_time = true;
                    break;
                }
                if arguments.verbose {
                    outln!(out, "FAIL");
                } else {
                    outln!(out, "FAIL at {label} ({})", site.tactic_name);
                    concise_progress = None;
                }
                outln!(out, "    {}", message.replace('\n', "\n    "));
                print_resume(out, arguments, site);
                record_audit_failure(&format_location(&site_location(site)), &message);
                counts.site_failures += 1;
                stop = !arguments.keep_going;
            }
        }
        // The claim's rewrites are verified together once its last selected
        // site has been expanded.
        if !pending.is_empty() && (!next_is_same_claim || capped || stop) {
            if arguments.verbose {
                out!(
                    out,
                    "CLAIM {} verify {} rewrite(s) ... ",
                    site.claim,
                    pending.len()
                );
            }
            let rewrites = pending
                .iter()
                .map(|(_, expanded)| expanded.as_str())
                .collect::<Vec<_>>();
            match verify_claim_rewrites(
                current,
                &site.claim,
                &rewrites,
                &arguments.limits,
                deadline,
            ) {
                Ok(cost) => {
                    counts.audited_sites += pending.len();
                    if arguments.verbose {
                        outln!(out, "ok ({cost})");
                    } else if let Some(progress) = concise_progress.as_mut() {
                        progress.passed += pending.len();
                        if !next_is_same_claim {
                            outln!(out, "ok ({} sites)", progress.passed);
                        } else {
                            outln!(
                                out,
                                "partial ({}/{} sites passed)",
                                progress.passed,
                                progress.total
                            );
                        }
                        concise_progress = None;
                    }
                }
                Err(failures) => {
                    if Instant::now() >= deadline
                        || failures
                            .iter()
                            .any(|(_, message)| message == RUN_LIMIT_EXHAUSTED)
                    {
                        outln!(out, "STOPPED");
                        outln!(out, "    {RUN_LIMIT_EXHAUSTED}");
                        out_of_time = true;
                        break;
                    }
                    outln!(out, "FAIL");
                    concise_progress = None;
                    for (index, message) in &failures {
                        let failed = &selected[pending[*index].0];
                        outln!(
                            out,
                            "  {} ({})",
                            format_location(&site_location(failed)),
                            failed.tactic_name
                        );
                        outln!(out, "    {}", message.replace('\n', "\n    "));
                        record_audit_failure(&format_location(&site_location(failed)), message);
                    }
                    print_resume(out, arguments, &selected[pending[failures[0].0].0]);
                    counts.audited_sites += pending.len() - failures.len();
                    counts.site_failures += failures.len();
                    stop |= !arguments.keep_going;
                }
            }
            pending.clear();
        }
        if stop {
            stopped = true;
            break;
        }
        cursor += 1;
    }
    // Sites expanded but not yet verified with their claim were not audited;
    // a resumed run starts from the first of them.
    if let Some((first, _)) = pending.first() {
        cursor = *first;
    }

    if let Some(progress) = concise_progress.take() {
        outln!(
            out,
            "partial ({}/{} sites passed)",
            progress.passed,
            progress.total
        );
    }
    Ok(FileAudit {
        stopped: stopped || out_of_time,
        out_of_time,
        resume: selected.get(cursor).cloned(),
    })
}

/// Drops every source that is an excluded path or lies under one. An
/// exclusion that matches nothing is an error: it names a path that moved or
/// was never part of the audit, and silently auditing it again is what the
/// option exists to prevent.
fn without_excluded(sources: Vec<PathBuf>, exclude: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    if exclude.is_empty() {
        return Ok(sources);
    }
    let mut excluded = Vec::with_capacity(exclude.len());
    for path in exclude {
        let resolved = fs::canonicalize(path).map_err(|error| {
            format!("failed to resolve `--exclude {}`: {error}", path.display())
        })?;
        excluded.push((path, resolved, false));
    }
    let mut kept = Vec::with_capacity(sources.len());
    for source in sources {
        let resolved = fs::canonicalize(&source)
            .map_err(|error| format!("failed to resolve `{}`: {error}", source.display()))?;
        match excluded
            .iter_mut()
            .find(|(_, excluded, _)| resolved.starts_with(excluded))
        {
            Some((_, _, matched)) => *matched = true,
            None => kept.push(source),
        }
    }
    if let Some((path, _, _)) = excluded.iter().find(|(_, _, matched)| !matched) {
        return Err(format!(
            "`--exclude {}` matches no proof container in the audited path",
            path.display()
        ));
    }
    Ok(kept)
}

/// Selects audit sources with the target selection shared with `click
/// verify` and `click profile`, plus the repository root, which covers both
/// `examples/` and `mdtests/`.
fn audit_targets(path: &Path) -> Result<Vec<PathBuf>, String> {
    let examples = path.join("examples");
    let mdtests = path.join("mdtests");
    let paths = if examples.is_dir() && mdtests.is_dir() {
        let mut sources = audit_targets(&examples)?;
        sources.extend(find_mdtests(&mdtests)?);
        sources
    } else {
        match select_targets(path)? {
            TargetSelection::Mdtests(paths) => paths,
            TargetSelection::Sidecars(selection) => {
                selection.sidecars().map(Path::to_path_buf).collect()
            }
        }
    };
    // Changed-site selection compares these paths with the canonical paths in
    // the inventory.
    let mut sources = paths
        .into_iter()
        .map(|source| {
            fs::canonicalize(&source)
                .map_err(|error| format!("failed to resolve `{}`: {error}", source.display()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    sources.sort();
    sources.dedup();
    Ok(sources)
}

#[derive(Clone)]
struct AuditSource {
    container_source: String,
    click_source: String,
    c_sources: Vec<(String, String)>,
    inputs: VerificationInput,
    project: Option<ClickProject>,
    line_offset: usize,
    mdtest: Option<cli::MdTest>,
}

fn load_audit_source(path: &Path) -> Result<AuditSource, String> {
    let source = fs::read_to_string(path)
        .map_err(|error| format!("failed to read `{}`: {error}", path.display()))?;
    load_audit_source_from_text(path, source)
}

fn load_audit_source_from_text(
    path: &Path,
    container_source: String,
) -> Result<AuditSource, String> {
    if looks_like_mdtest(path) {
        let mdtest = cli::parse_mdtest(path, &container_source)?;
        let inputs = prepare_mdtest_inputs(&mdtest)?;
        let click_source = mdtest
            .click_source
            .clone()
            .ok_or_else(|| format!("mdtest `{}` has no ```click block", path.display()))?;
        let project = Some(cli::read_mdtest_click_project(
            path,
            &mdtest,
            &click_source,
        )?);
        return Ok(AuditSource {
            container_source,
            click_source,
            c_sources: mdtest.c_sources.clone(),
            inputs,
            project,
            line_offset: mdtest.click_start_line.saturating_sub(1),
            mdtest: Some(mdtest),
        });
    }
    let (project, inputs) = read_lone_sidecar_inputs(path, &container_source)?;
    let c_sources = match &inputs {
        VerificationInput::Bundle(sources) => sources.clone(),
        VerificationInput::Prepared(_) | VerificationInput::PreparedProgram(_) => Vec::new(),
    };
    Ok(AuditSource {
        click_source: container_source.clone(),
        container_source,
        c_sources,
        inputs,
        project: Some(project),
        line_offset: 0,
        mdtest: None,
    })
}

/// Read only the container expectation; never prepare its program inputs or
/// parse the Click source of a deliberately invalid fixture.
fn is_expected_failure_mdtest(path: &Path) -> Result<bool, String> {
    Ok(matches!(
        mdtest_expectation(path)?,
        Some(MdTestExpectation::FailContains(_))
    ))
}

/// A container's stated expectation, read from its Markdown alone, so a
/// container whose Click or C does not parse still has one.
fn mdtest_expectation(path: &Path) -> Result<Option<MdTestExpectation>, String> {
    if !looks_like_mdtest(path) {
        return Ok(None);
    }
    let markdown = fs::read_to_string(path)
        .map_err(|error| format!("failed to read `{}`: {error}", path.display()))?;
    Ok(cli::parse_mdtest(path, &markdown)?.expectation)
}

#[cfg(test)]
fn without_expected_failure_mdtests(sources: Vec<PathBuf>) -> Result<Vec<PathBuf>, String> {
    let mut kept = Vec::new();
    for source in sources {
        if !is_expected_failure_mdtest(&source)? {
            kept.push(source);
        }
    }
    Ok(kept)
}

fn inventory_sites(sources: &[PathBuf]) -> Result<Vec<AuditSite>, String> {
    let mut sites = BTreeMap::new();
    for source_path in sources {
        let canonical_path = fs::canonicalize(source_path)
            .map_err(|error| format!("failed to resolve `{}`: {error}", source_path.display()))?;
        if is_expected_failure_mdtest(&canonical_path)? {
            continue;
        }
        let source = load_audit_source(&canonical_path)?;
        let AuditSource {
            click_source,
            c_sources: _,
            inputs,
            project,
            line_offset,
            ..
        } = source;
        let syntactic_sites = match (&project, &inputs) {
            (Some(project), _) => {
                project_smart_tactic_source_sites(project, &inputs.program_inputs())
            }
            (None, inputs) => smart_tactic_source_sites(&click_source, &inputs.program_inputs()),
        }
        .map_err(|error| {
            format!(
                "could not inventory smart tactics in `{}`: {}",
                canonical_path.display(),
                error.report()
            )
        })?;
        let names = claim_ids(project.as_ref(), &click_source, &inputs.program_inputs())
            .unwrap_or_default();
        for syntactic in syntactic_sites {
            let position = syntactic.position;
            let claim_shown = names
                .get(&syntactic.claim_label)
                .map_or_else(|| syntactic.claim_label.clone(), ToString::to_string);
            let container_position = SourcePosition {
                line: position.line + line_offset,
                column: position.column,
                origin: None,
            };
            let key = (
                canonical_path.clone(),
                container_position.line,
                container_position.column,
            );
            sites.entry(key).or_insert(AuditSite {
                click_path: canonical_path.clone(),
                position: container_position,
                click_position: position,
                claim: syntactic.claim_label,
                claim_shown,
                tactic_name: syntactic.tactic_name,
            });
        }
    }
    Ok(sites.into_values().collect())
}

/// The claims whose verification ran the implicit closer, the implicit loop
/// closer, or an implicit script tail, from the events of one source's
/// verification.
fn implicit_claims(
    events: Vec<click::instrumentation::VerificationEvent>,
    session: &ProgramVerificationSession,
) -> BTreeSet<String> {
    let mut claims = events
        .into_iter()
        .filter_map(|event| match event {
            click::instrumentation::VerificationEvent::TacticStarted(tactic)
                if tactic.tactic_name == click::instrumentation::IMPLICIT_SOLVE_TACTIC
                    || tactic.tactic_name
                        == click::instrumentation::IMPLICIT_LOOP_CLOSER_TACTIC
                    || tactic.tactic_name == click::instrumentation::IMPLICIT_TAIL_TACTIC =>
            {
                Some(tactic.claim)
            }
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    // Verifying a dependency can run its own implicit closer.
    // The audit rewrites only proofs in the selected container.
    claims.retain(|claim| !session.is_library_dependency_claim(claim));
    claims
}

/// One site per claim whose bare simple tactics the implicit closer proves,
/// or whose script's implicit tail runs C or closes a goal, and which holds
/// no smart site: its whole expansion must verify without the implicit
/// `close()`, so the audit expands it as it does a claim of smart sites.
/// `claims` come from the source's session verification, and `smart` are the
/// source's smart sites.
fn implicit_sites(
    canonical_path: &Path,
    source: &AuditSource,
    claims: BTreeSet<String>,
    smart: &[AuditSite],
    keep_going: bool,
) -> Result<(Vec<AuditSite>, Vec<String>), String> {
    let mut sites = Vec::new();
    let mut failures = Vec::new();
    if claims.is_empty() {
        return Ok((sites, failures));
    }
    let smart_claims = smart
        .iter()
        .map(|site| site.claim.as_str())
        .collect::<BTreeSet<_>>();
    let smart_positions = smart
        .iter()
        .map(|site| (site.click_position.line, site.click_position.column))
        .collect::<BTreeSet<_>>();
    let names = claim_ids(
        source.project.as_ref(),
        &source.click_source,
        &source.inputs.program_inputs(),
    )
    .map_err(|error| {
        format!(
            "could not inventory source claims in `{}`: {}",
            canonical_path.display(),
            error.report()
        )
    })?;
    for claim in claims {
        // Verification may run an unwritten contract or imported dependency.
        // Only a claim selectable in this source has a proof to expand here.
        if !names.contains_key(&claim) {
            continue;
        }
        if smart_claims.contains(claim.as_str()) {
            continue;
        }
        let click_position =
            match claim_source_position_for_source(source, &source.click_source, &claim) {
                Ok(position) => position,
                Err(message) if keep_going => {
                    failures.push(format!("{}: {message}", canonical_path.display()));
                    continue;
                }
                Err(message) => return Err(message),
            };
        // Runtime instrumentation can name the same generated proof through
        // both its body-safety and synthetic ensure labels. The source site is
        // already inventoried under its canonical label.
        if smart_positions.contains(&(click_position.line, click_position.column)) {
            continue;
        }
        sites.push(AuditSite {
            click_path: canonical_path.to_path_buf(),
            position: SourcePosition {
                line: click_position.line + source.line_offset,
                column: click_position.column,
                origin: None,
            },
            click_position,
            claim_shown: names
                .get(&claim)
                .map_or_else(|| claim.clone(), ToString::to_string),
            claim,
            tactic_name: click::instrumentation::IMPLICIT_SOLVE_TACTIC.to_string(),
        });
    }
    Ok((sites, failures))
}

/// One `--claim`: a label, or the claim covering a source location, which
/// also names the one file it is in.
#[derive(Clone, Debug, Eq, PartialEq)]
struct AuditClaim {
    /// As the user wrote it.
    requested: String,
    label: String,
    path: Option<PathBuf>,
}

impl AuditClaim {
    fn selects(&self, site: &AuditSite) -> bool {
        site.claim == self.label
            && self
                .path
                .as_ref()
                .is_none_or(|path| *path == site.click_path)
    }
}

/// Resolves each `--claim`: a label as written, or `FILE:LINE[:COLUMN]`, the
/// claim whose clause or proof covers that line of one audited file.
fn resolve_audit_claims(sources: &[PathBuf], claims: &[String]) -> Result<Vec<AuditClaim>, String> {
    claims
        .iter()
        .map(|requested| {
            let claim = click::surface::strip_printed_owner(requested);
            let Some(location) = cli::parse_claim_location(claim) else {
                return Ok(AuditClaim {
                    requested: requested.clone(),
                    label: claim.to_string(),
                    path: None,
                });
            };
            let (path, _, _) = location?;
            let mut named = sources
                .iter()
                .filter(|source| cli::same_file(&path, source))
                .collect::<Vec<_>>();
            named.dedup();
            let source_path = match named[..] {
                [source] => source,
                [] => {
                    return Err(format!(
                        "`{requested}` names a location in `{}`, which this audit does not read",
                        path.display()
                    ));
                }
                _ => {
                    return Err(format!(
                        "`{requested}` names `{}`, which matches several audited files; name it by its path",
                        path.display()
                    ));
                }
            };
            let canonical = fs::canonicalize(source_path).map_err(|error| {
                format!("failed to resolve `{}`: {error}", source_path.display())
            })?;
            let source = load_audit_source(&canonical)?;
            let claim = cli::claim_at_argument(
                requested,
                &canonical,
                source.line_offset,
                source.project.as_ref(),
                &source.click_source,
                &source.inputs,
                // Audit sites carry the label of the proof that writes them.
                click::surface::ClaimLocationScope::ProofUnit,
            )
            .expect("a parsed claim location")?;
            Ok(AuditClaim {
                requested: requested.clone(),
                label: claim.label.as_str().to_string(),
                path: Some(canonical),
            })
        })
        .collect()
}

/// Checks the `--claim` selections against `sites`: every claim must select
/// sites in one file, and, with `require_found`, in at least one. Before
/// discovery only the smart sites are known, so a claim the implicit closer
/// alone proves is found later.
fn check_claim_sites(
    sites: &[AuditSite],
    claims: &[AuditClaim],
    require_found: bool,
) -> Result<(), String> {
    for claim in claims {
        let paths = sites
            .iter()
            .filter(|site| claim.selects(site))
            .map(|site| site.click_path.clone())
            .collect::<BTreeSet<_>>();
        if paths.is_empty() {
            if !require_found {
                continue;
            }
            if claim.path.is_some() {
                return Err(format!(
                    "`{}` names claim `{}`, which has no smart tactic to audit",
                    claim.requested,
                    display_source_names(&claim.label)
                ));
            }
            let known = sites
                .iter()
                .map(|site| site.claim.as_str())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .take(12)
                .collect::<Vec<_>>()
                .join(", ");
            return Err(format!(
                "unknown audit claim `{}`{}",
                claim.requested,
                if known.is_empty() {
                    String::new()
                } else {
                    format!("; known claims include: {known}")
                }
            ));
        }
        if paths.len() > 1 {
            return Err(format!(
                "audit claim `{}` is ambiguous across: {}; name one sidecar as the audit target, or select the claim by `FILE:LINE`",
                claim.requested,
                paths
                    .iter()
                    .map(|path| path.display().to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
    }
    Ok(())
}

/// What `--changed-since` compares against, read once per run.
struct ChangedScope {
    repo: PathBuf,
    revision: String,
    /// The verifier or the audit itself changed, so every site is selected.
    full: bool,
}

impl ChangedScope {
    fn new(first_source: &Path, revision: &str) -> Result<Self, String> {
        let repo = git_repo_root(first_source)?;
        let revision = git_commit_id(&repo, revision)?;
        let full = engine_changed(&repo, &revision)?;
        if full {
            println!("  full audit: Click verifier or audit implementation changed");
        }
        Ok(Self {
            repo,
            revision,
            full,
        })
    }

    /// The sites of one source whose claims changed since the revision.
    fn select(
        &self,
        source_path: &Path,
        source_sites: Vec<AuditSite>,
    ) -> Result<Vec<AuditSite>, String> {
        if self.full || source_sites.is_empty() {
            return Ok(source_sites);
        }
        let (repo, revision) = (&self.repo, self.revision.as_str());
        let current = load_audit_source(source_path)?;
        let Some(baseline) = load_baseline_audit_source(repo, revision, source_path)? else {
            println!(
                "  full sidecar: `{}` is absent or incomplete at {revision}",
                source_path.display()
            );
            return Ok(source_sites);
        };
        let current_refs = source_refs(&current.c_sources);
        let baseline_refs = source_refs(&baseline.c_sources);
        let selection = match c_incremental_selection(
            &current.click_source,
            &current_refs,
            &baseline.click_source,
            &baseline_refs,
        ) {
            Ok(selection) => selection,
            Err(error) => {
                println!(
                    "  full sidecar: `{}` could not be compared semantically: {}",
                    source_path.display(),
                    error.report()
                );
                return Ok(source_sites);
            }
        };
        if selection.full_rebuild {
            return Ok(source_sites);
        }
        let functions = selection
            .selected_functions
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        let owners = match claim_owners(
            current.project.as_ref(),
            &current.click_source,
            &current.inputs.program_inputs(),
        ) {
            Ok(owners) => owners,
            Err(error) => {
                println!(
                    "  full sidecar: the claims of `{}` could not be read: {}",
                    source_path.display(),
                    error.report()
                );
                return Ok(source_sites);
            }
        };
        Ok(select_function_sites(&source_sites, &owners, &functions))
    }
}

/// The sites whose claims the `functions` own. A claim whose owner the
/// source does not name, such as program termination, is kept.
fn select_function_sites(
    sites: &[AuditSite],
    owners: &BTreeMap<String, String>,
    functions: &BTreeSet<&str>,
) -> Vec<AuditSite> {
    sites
        .iter()
        .filter(|site| {
            owners
                .get(&site.claim)
                .is_none_or(|owner| functions.contains(owner.as_str()))
        })
        .cloned()
        .collect()
}

fn engine_changed(repo: &Path, revision: &str) -> Result<bool, String> {
    let click_engine_checkout = repo.join("src/surface.rs").is_file()
        && repo.join("src/kernel").is_dir()
        && fs::read_to_string(repo.join("Cargo.toml"))
            .is_ok_and(|manifest| manifest.contains("name = \"click\""));
    if !click_engine_checkout {
        return Ok(false);
    }
    // A worktree diff can run repository-configured conversion programs.
    // Compare the index to the baseline, then hash tracked bytes directly.
    let query = |args: &[&str]| -> Result<Vec<u8>, String> {
        let output = crate::git::git_command()?
            .current_dir(repo)
            .args(args)
            .output()
            .map_err(|e| format!("failed to run git: {e}"))?;
        if !output.status.success() {
            return Err("cannot read the Git index for changed audit".into());
        }
        Ok(output.stdout)
    };
    let paths = ["src", "library", "Cargo.toml", "Cargo.lock"];
    let mut diff = vec![
        "diff-index",
        "--cached",
        "--no-ext-diff",
        "--no-textconv",
        "--name-only",
        "-z",
        revision,
        "--",
    ];
    diff.extend(paths);
    let changed = query(&diff)?;
    if !changed.is_empty() {
        return Ok(true);
    }
    let mut list = vec!["ls-files", "--stage", "-z", "--"];
    list.extend(paths);
    let index = query(&list)?;
    let mut tracked = Vec::new();
    for record in index.split(|b| *b == 0).filter(|r| !r.is_empty()) {
        let Ok(record) = std::str::from_utf8(record) else {
            return Ok(true);
        };
        let (metadata, name) = record.split_once('\t').ok_or("invalid Git index entry")?;
        let id = metadata
            .split_whitespace()
            .nth(1)
            .ok_or("missing Git object id")?;
        if !fs::symlink_metadata(repo.join(name)).is_ok_and(|m| m.is_file()) {
            return Ok(true);
        }
        tracked.push((name, id));
    }
    for batch in tracked.chunks(64) {
        let mut args = vec!["hash-object", "--no-filters", "--"];
        args.extend(batch.iter().map(|(path, _)| *path));
        let hashes = query(&args)?;
        let hashes = std::str::from_utf8(&hashes).map_err(|_| "invalid Git hash")?;
        if !hashes.lines().eq(batch.iter().map(|(_, id)| *id)) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn load_baseline_audit_source(
    repo: &Path,
    revision: &str,
    path: &Path,
) -> Result<Option<AuditSource>, String> {
    let Some(container_source) = git_show(repo, revision, path)? else {
        return Ok(None);
    };
    if looks_like_mdtest(path) {
        return load_audit_source_from_text(path, container_source).map(Some);
    }
    if !click_import_sites(&container_source)
        .map_err(|error| error.report())?
        .is_empty()
    {
        // Historical graph loading needs every imported file at the selected
        // revision. Falling back to the ordinary full audit is safe.
        return Ok(None);
    }
    let parent = containing_directory(path);
    let mut c_sources = Vec::new();
    for name in verifying_source_paths(&container_source).map_err(|error| {
        format!(
            "could not read baseline sidecar `{}`: {}",
            path.display(),
            error.report()
        )
    })? {
        let source_path = parent.join(&name);
        let Some(source) = git_show(repo, revision, &source_path)? else {
            return Ok(None);
        };
        c_sources.push((name, source));
    }
    Ok(Some(AuditSource {
        click_source: container_source.clone(),
        container_source,
        inputs: VerificationInput::Bundle(c_sources.clone()),
        project: None,
        c_sources,
        line_offset: 0,
        mdtest: None,
    }))
}

fn canonicalize_location(location: &SourceLocation) -> Result<SourceLocation, String> {
    let path = fs::canonicalize(&location.path)
        .map_err(|error| format!("failed to resolve `{}`: {error}", location.path.display()))?;
    Ok(SourceLocation {
        path,
        line: location.line,
        column: location.column,
    })
}

fn first_site_at_or_after(sites: &[AuditSite], start: Option<&SourceLocation>) -> usize {
    start.map_or(0, |start| {
        sites.partition_point(|site| site_location(site) < *start)
    })
}

fn site_location(site: &AuditSite) -> SourceLocation {
    SourceLocation {
        path: site.click_path.clone(),
        line: site.position.line,
        column: site.position.column,
    }
}

fn format_location(location: &SourceLocation) -> String {
    format!(
        "{}:{}:{}",
        location.path.display(),
        location.line,
        location.column
    )
}

/// Records one audit failure for the nightly report, by the location
/// `click audit --claim` selects (or the source path, for a failure before
/// any claim ran). This binary's own tests audit fixtures that are meant to
/// fail, under the nightly's report directory too, so they record nothing.
/// One `expansion.failures.tsv` line: `failed`, `site` or `container`, the
/// container, the site or container name, the message's first line, two
/// empty columns, and the command that reproduces it.
fn expansion_failure_line(name: &str, message: &str) -> String {
    let site_path = name.rsplit_once(':').and_then(|(rest, column)| {
        let (path, line) = rest.rsplit_once(':')?;
        (column.parse::<usize>().is_ok() && line.parse::<usize>().is_ok()).then_some(path)
    });
    let (container, kind, reproduce) = match site_path {
        Some(path) => (
            path,
            "site",
            format!(
                "click audit expansion --claim {} {}",
                cli::shell_quote(name),
                cli::shell_quote(path)
            ),
        ),
        None => (
            name,
            "container",
            format!("click audit expansion {}", cli::shell_quote(name)),
        ),
    };
    let summary = message
        .lines()
        .find(|line| !line.trim().is_empty())
        .unwrap_or("");
    format!(
        "failed\t{kind}\t{container}\t{name}\t{}\t\t\t{reproduce}\n",
        summary.replace('\t', " ")
    )
}

/// The expansion audit's failures this run, as `expansion.failures.tsv`
/// lines, the format the lowering audits' failures files share.
static EXPANSION_FAILURES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

fn record_audit_failure(name: &str, message: &str) {
    if cfg!(test) {
        return;
    }
    // Relative to where the audit ran, so the command reproduces it in
    // another checkout.
    let relative = std::env::current_dir().ok().and_then(|directory| {
        name.strip_prefix(&format!("{}/", directory.display()))
            .map(str::to_string)
    });
    let name_here = relative.as_deref().unwrap_or(name);
    if let Ok(mut failures) = EXPANSION_FAILURES.lock() {
        failures.push(expansion_failure_line(name_here, message));
    }
    click::nightly_report::record(
        "audit",
        &click::nightly_report::NightlyResult {
            kind: "audit",
            name: relative.as_deref().unwrap_or(name),
            passed: false,
            seconds: 0.0,
            message: Some(message),
        },
    );
}

fn reproduce_claim_command(
    arguments: &Arguments,
    site: &AuditSite,
    whole_claim: bool,
    site_count: usize,
) -> String {
    let mut location = site_location(site);
    if let Ok(directory) = std::env::current_dir()
        && let Ok(relative) = location.path.strip_prefix(directory)
    {
        location.path = relative.to_path_buf();
    }
    let mut claim = arguments.clone();
    claim.path = location.path.clone();
    claim.claims = vec![site.claim.clone()];
    claim.changed_since = None;
    claim.exclude.clear();
    claim.max_sites = (!whole_claim).then_some(site_count);
    claim.keep_going = false;
    claim.verbose = true;
    resume_command(&claim, (!whole_claim).then_some(&location))
}

fn audit_phase_error(phase: &str, message: String) -> String {
    if message == RUN_LIMIT_EXHAUSTED {
        message
    } else {
        format!("{phase}: {message}")
    }
}

fn print_resume(out: &mut AuditOutput, arguments: &Arguments, site: &AuditSite) {
    outln!(out, "RESUME:");
    outln!(
        out,
        "  {}",
        resume_command(arguments, Some(&site_location(site)))
    );
}

/// Where one source's progress goes: straight to stdout, or into a buffer
/// printed whole when the source finishes, so sources audited in parallel
/// do not interleave their rows.
struct AuditOutput {
    buffer: Option<String>,
}

impl AuditOutput {
    fn stdout() -> Self {
        Self { buffer: None }
    }

    fn buffered() -> Self {
        Self {
            buffer: Some(String::new()),
        }
    }

    fn write(&mut self, text: std::fmt::Arguments<'_>) {
        match &mut self.buffer {
            Some(buffer) => {
                let _ = std::fmt::Write::write_fmt(buffer, text);
            }
            None => {
                let mut stdout = std::io::stdout().lock();
                let _ = stdout.write_fmt(text);
                let _ = stdout.flush();
            }
        }
    }
}

fn resume_command(arguments: &Arguments, location: Option<&SourceLocation>) -> String {
    let limits = &arguments.limits;
    let mut words = vec![
        "click".to_string(),
        "audit".to_string(),
        "expansion".to_string(),
        "--session-work-limit".to_string(),
        limits.session.work.to_string(),
        "--expansion-work-limit".to_string(),
        limits.expansion.work.to_string(),
        "--verification-work-limit".to_string(),
        limits.verification.work.to_string(),
        "--performance-slack".to_string(),
        limits.performance_slack.to_string(),
        "--session-time-limit".to_string(),
        format_duration(limits.session.time),
        "--expansion-time-limit".to_string(),
        format_duration(limits.expansion.time),
        "--verification-time-limit".to_string(),
        format_duration(limits.verification.time),
        "--time-limit".to_string(),
        format_duration(arguments.time_limit),
    ];
    if arguments.keep_going {
        words.push("--keep-going".to_string());
    }
    for excluded in &arguments.exclude {
        words.push("--exclude".to_string());
        words.push(excluded.display().to_string());
    }
    if arguments.verbose {
        words.push("--verbose".to_string());
    }
    for claim in &arguments.claims {
        words.push("--claim".to_string());
        words.push(claim.clone());
    }
    if let Some(revision) = &arguments.changed_since {
        words.push("--changed-since".to_string());
        words.push(revision.clone());
    }
    if let Some(max_sites) = arguments.max_sites {
        words.push("--max-sites".to_string());
        words.push(max_sites.to_string());
    }
    if let Some(location) = location {
        words.push("--start-at".to_string());
        words.push(format_location(location));
    }
    words.push(arguments.path.display().to_string());
    words
        .into_iter()
        .map(|word| shell_quote(&word))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The cost of each check of one site audited alone.
#[cfg(test)]
struct SiteTimings {
    expansion: PhaseCost,
    session_verification: PhaseCost,
    cold_verification: Option<(PhaseCost, PhaseCost)>,
    reexpansion: PhaseCost,
}

/// Audits one site alone, verifying its rewrite in the session by itself.
#[cfg(test)]
fn audit_site(
    site: &AuditSite,
    worker: &mut AuditSessionWorker,
    limits: &AuditLimits,
    cold_reverify: bool,
    deadline: Instant,
) -> Result<SiteTimings, String> {
    let rewrite = audit_site_rewrite(site, worker, limits, cold_reverify, deadline)?;
    let session_verification =
        verify_rewrite_in_session(worker, &site.claim, &rewrite.expanded, limits, deadline)?;
    Ok(SiteTimings {
        expansion: rewrite.expansion,
        session_verification,
        cold_verification: rewrite.cold_verification,
        reexpansion: rewrite.reexpansion,
    })
}

/// One site's checked rewrite. The caller verifies it in the retained
/// session, together with the rest of its claim's.
struct SiteRewrite {
    /// The proof container with this one site expanded.
    expanded: String,
    expansion: PhaseCost,
    cold_verification: Option<(PhaseCost, PhaseCost)>,
    reexpansion: PhaseCost,
}

fn render_site_rewrite(rewrite: &SiteRewrite) -> String {
    match rewrite.cold_verification {
        Some((original, rewritten)) => format!(
            "expanded (expand {}, cold original {original}, cold rewritten {rewritten}, \
             reexpand {})",
            rewrite.expansion, rewrite.reexpansion,
        ),
        None => format!(
            "expanded (expand {}, cold replay not run, reexpand {})",
            rewrite.expansion, rewrite.reexpansion,
        ),
    }
}

/// Expands one site and checks everything about the rewrite that does not
/// need the retained session: the cold comparison and the re-expansion fixed
/// point.
#[derive(Debug)]
struct ClaimAuditReport {
    detail: String,
    work_increase: Option<String>,
}

/// Audits every smart site of one claim in a single expansion.
///
/// The claim is expanded once with all its sites, the expanded claim must
/// keep no smart tactic, and it is verified in the retained session and
/// through the cold direct entry point beside the original. Returns the
/// phase costs for the progress row.
fn audit_claim_rewrite(
    site: &AuditSite,
    worker: &mut AuditSessionWorker,
    limits: &AuditLimits,
    deadline: Instant,
    verbose: bool,
) -> Result<ClaimAuditReport, String> {
    let (expanded, expansion) = if let Some((expanded_click, cost)) = worker
        .expand_original_claim(&site.claim, limits.expansion.within(deadline)?)
        .map_err(|error| audit_phase_error("expansion", error))?
    {
        let expanded = match &worker.source.mdtest {
            Some(mdtest) => {
                mdtest.replace_click_source(&worker.source.container_source, &expanded_click)?
            }
            None => expanded_click,
        };
        (expanded, cost)
    } else {
        run_phase("expansion", limits.expansion.within(deadline)?, || {
            expand_claim_with_source(&site.click_path, &worker.source, &site.claim)
        })
        .map_err(|error| audit_phase_error("expansion", error))?
    };
    let original = worker.source.container_source.clone();
    // Runtime discovery can observe an implicit tail after an already
    // complete explicit script. Its unchanged expansion must still pass
    // cold verification with proof search disabled.
    let expanded_click_source =
        rewritten_click_source(&worker.source, &expanded).map_err(|error| {
            format!("expanded proof container did not parse (report this as a bug): {error}")
        })?;
    claim_source_position_for_source(&worker.source, &expanded_click_source, &site.claim)
        .map_err(|error| audit_phase_error("expanded source", error))?;

    // The same `close()` spelling can check a fact directly or invoke
    // search. Cold replay below enforces the fixed point by disabling
    // search in this claim, including the fallback of each `close()`.
    let retained = verify_rewrite_in_session(worker, &site.claim, &expanded, limits, deadline)
        .map_err(|error| audit_phase_error("retained replay", error))?;
    // These cold checks share no verification state. The original's cost is
    // diagnostic; only successful, bounded replay of the rewrite is required.
    let cold_source = worker.source.clone();
    let cold_limit = limits.verification.within(deadline)?;
    let (original_cost, replay) = thread::scope(|scope| {
        let expanded_check = verification_worker("click-audit-cold-rewritten")
            .spawn_scoped(scope, || {
                cold_verify_expansion(&expanded, &cold_source, &site.claim, cold_limit, true)
            })
            .map_err(|error| format!("failed to start cold replay: {error}"))?;
        let original_cost = cold_verify(
            &original,
            &worker.source,
            &site.claim,
            cold_limit,
            "original proof-unit verification",
        );
        let replay = expanded_check
            .join()
            .map_err(|_| format!(
                "cold rewritten verification thread panicked for `{}` in `{}` (report this as a bug and include the `click audit` command)",
                site.claim,
                site.click_path.display()
            ))??;
        Ok::<_, String>((original_cost, replay))
    })?;
    let mut report = claim_audit_report(
        format!("expand {expansion}, verify {retained}"),
        original_cost,
        replay.cost,
        limits.performance_slack,
    );
    if verbose {
        report.detail.push_str(&proof_speed(
            &worker.source,
            &expanded_click_source,
            &site.claim,
            replay.claim_elapsed,
            cold_limit,
        ));
    }
    Ok(report)
}

/// A partial selection uses one capture and one rewritten claim check,
/// regardless of its site count. Its fixed-point inventory consults only
/// emitted regions, so unselected automation remains outside the request.
fn audit_selected_claim_rewrite(
    sites: &[AuditSite],
    worker: &mut AuditSessionWorker,
    limits: &AuditLimits,
    deadline: Instant,
    verbose: bool,
) -> Result<ClaimAuditReport, String> {
    let first = &sites[0];
    let source = &worker.source;
    let (artifact, expansion) =
        expand_selected_sites(sites, source, limits.expansion.within(deadline)?)?;
    let original_cost = cold_verify(
        &source.container_source,
        source,
        &first.claim,
        limits.verification.within(deadline)?,
        "original proof-unit verification",
    );
    let (expanded, fixed_point, replay, size) = artifact
        .with_checked_closers(|| {
            let fixed_point =
                check_selected_fixed_point(source, &artifact, limits.expansion.within(deadline)?)?;
            let expanded_click = &artifact.source;
            let expanded = selected_rewrite_container(source, &artifact)?;
            // Unselected automation keeps running, including the implicit closer.
            let cold_limit = limits.verification.within(deadline)?;
            let replay = cold_verify_expansion(&expanded, source, &first.claim, cold_limit, false)?;
            let size = verbose.then(|| {
                proof_speed(
                    source,
                    expanded_click,
                    &first.claim,
                    replay.claim_elapsed,
                    cold_limit,
                )
            });
            Ok::<_, String>((expanded, fixed_point, replay, size))
        })
        .map_err(|error| audit_phase_error("expanded source", error.report()))??;
    let retained = verify_rewrite_in_session(worker, &first.claim, &expanded, limits, deadline)
        .map_err(|error| audit_phase_error("retained replay", error))?;
    let mut report = claim_audit_report(
        format!("expand {expansion}, fixed point {fixed_point}, verify {retained}"),
        original_cost,
        replay.cost,
        limits.performance_slack,
    );
    if let Some(size) = size {
        report.detail.push_str(&size);
    }
    Ok(report)
}

fn expand_selected_sites(
    sites: &[AuditSite],
    source: &AuditSource,
    limit: PhaseLimit,
) -> Result<(click::surface::SelectedTacticExpansion, PhaseCost), String> {
    let positions = sites
        .iter()
        .map(|site| site.click_position.clone())
        .collect::<Vec<_>>();
    run_phase("expansion", limit, || {
        use click::surface::*;
        match (&source.project, &source.inputs) {
            (Some(project), inputs) => {
                expand_project_tactics_source_at(project, &inputs.program_inputs(), &positions)
            }
            (None, inputs) => {
                expand_tactics_source_at(&source.click_source, &inputs.program_inputs(), &positions)
            }
        }
        .map_err(|error| error.report())
    })
    .map_err(|error| audit_phase_error("expansion", error))
}

fn check_selected_fixed_point(
    source: &AuditSource,
    artifact: &click::surface::SelectedTacticExpansion,
    limit: PhaseLimit,
) -> Result<PhaseCost, String> {
    let ((), cost) = run_phase("selected fixed point", limit, || {
        let positions = smart_sites_for_source(
            &artifact.source,
            &source.inputs,
            source.project.as_ref(),
        )?
        .into_iter()
        .map(|site| ((site.position.line, site.position.column), site.tactic_name))
        .collect::<BTreeMap<_, _>>();
        let (mut line, mut column, mut region) = (1, 1, 0);
        for (offset, character) in artifact.source.char_indices() {
            while artifact
                .replacement_spans
                .get(region)
                .is_some_and(|span| span.end <= offset)
            {
                region += 1;
            }
            if artifact
                .replacement_spans
                .get(region)
                .is_some_and(|span| span.contains(&offset))
                && let Some(tactic) = positions.get(&(line, column))
            {
                return Err(format!(
                    "selected expansion introduced smart tactic `{tactic}`; its rewrite is not a fixed point"
                ));
            }
            if character == '\n' {
                line += 1;
                column = 1;
            } else {
                column += 1;
            }
        }
        Ok(())
    })
    .map_err(|error| audit_phase_error("expansion fixed point", error))?;
    Ok(cost)
}

fn selected_rewrite_container(
    source: &AuditSource,
    artifact: &click::surface::SelectedTacticExpansion,
) -> Result<String, String> {
    let expanded = if let Some(mdtest) = &source.mdtest {
        mdtest.replace_click_source(&source.container_source, &artifact.source)?
    } else {
        artifact.source.clone()
    };
    if expanded == source.container_source
        && artifact
            .replacement_spans
            .iter()
            .all(std::ops::Range::is_empty)
    {
        return Err("expansion did not emit a selected proof region".into());
    }
    Ok(expanded)
}

/// The proof container with every smart site of `claim_label` expanded.
fn expand_claim_with_source(
    click_path: &Path,
    source: &AuditSource,
    claim_label: &str,
) -> Result<String, String> {
    let expanded_click = match (&source.project, &source.inputs) {
        (Some(project), inputs) => {
            expand_project_claim_source_by_label(project, &inputs.program_inputs(), claim_label)
        }
        (None, VerificationInput::Bundle(sources)) => {
            expand_c_claim_source_by_label(&source.click_source, &source_refs(sources), claim_label)
        }
        (None, VerificationInput::Prepared(imports)) => {
            expand_c_prepared_claim_source_by_label(&source.click_source, imports, claim_label)
        }
        (None, VerificationInput::PreparedProgram(import)) => {
            expand_program_prepared_claim_source_by_label(&source.click_source, import, claim_label)
        }
    }
    .map_err(|error| error.report())?;
    if looks_like_mdtest(click_path) {
        source
            .mdtest
            .as_ref()
            .expect("markdown audit sources retain their parsed container")
            .replace_click_source(&source.container_source, &expanded_click)
    } else {
        Ok(expanded_click)
    }
}

fn smart_sites_for_source(
    source: &str,
    inputs: &VerificationInput,
    project: Option<&ClickProject>,
) -> Result<Vec<click::surface::SmartTacticSourceSite>, String> {
    let sites = match (project, inputs) {
        (Some(project), _) => project_smart_tactic_source_sites(
            &project.with_entry_source(source.to_string()),
            &inputs.program_inputs(),
        ),
        (None, inputs) => smart_tactic_source_sites(source, &inputs.program_inputs()),
    };
    sites.map_err(|error| error.report())
}

fn audit_site_rewrite(
    site: &AuditSite,
    worker: &mut AuditSessionWorker,
    limits: &AuditLimits,
    cold_reverify: bool,
    deadline: Instant,
) -> Result<SiteRewrite, String> {
    let source = &worker.source;
    let (artifact, expansion) = expand_selected_sites(
        std::slice::from_ref(site),
        source,
        limits.expansion.within(deadline)?,
    )?;
    // Keep original verification outside the checked-closer scope. A
    // byte-identical rewrite can still change how those closers are checked.
    let original_cost = if cold_reverify {
        Some(cold_verify(
            &source.container_source,
            source,
            &site.claim,
            limits.verification.within(deadline)?,
            "original proof-unit verification",
        )?)
    } else {
        None
    };
    artifact
        .with_checked_closers(|| {
            let expanded = selected_rewrite_container(source, &artifact)?;
            let reexpansion =
                check_selected_fixed_point(source, &artifact, limits.expansion.within(deadline)?)?;
            let cold_verification = if let Some(original_cost) = original_cost {
                let limit = limits.verification.within(deadline)?;
                let expanded_cost =
                    cold_verify_expansion(&expanded, source, &site.claim, limit, false)?.cost;
                Some((original_cost, expanded_cost))
            } else {
                claim_source_position_for_source(source, &artifact.source, &site.claim)?;
                None
            };
            Ok(SiteRewrite {
                expanded,
                expansion,
                cold_verification,
                reexpansion,
            })
        })
        .map_err(|error| audit_phase_error("expanded source", error.report()))?
}

/// The single contiguous edit that turns `original` into `rewritten`.
fn rewrite_edit<'a>(original: &str, rewritten: &'a str) -> (std::ops::Range<usize>, &'a str) {
    let mut prefix = original
        .bytes()
        .zip(rewritten.bytes())
        .take_while(|(left, right)| left == right)
        .count();
    while !original.is_char_boundary(prefix) || !rewritten.is_char_boundary(prefix) {
        prefix -= 1;
    }
    let limit = original.len().min(rewritten.len()) - prefix;
    let mut suffix = original
        .bytes()
        .rev()
        .zip(rewritten.bytes().rev())
        .take(limit)
        .take_while(|(left, right)| left == right)
        .count();
    while !original.is_char_boundary(original.len() - suffix)
        || !rewritten.is_char_boundary(rewritten.len() - suffix)
    {
        suffix -= 1;
    }
    (
        prefix..original.len() - suffix,
        &rewritten[prefix..rewritten.len() - suffix],
    )
}

/// Applies every single-site rewrite of `original` to one copy of it.
/// `None` when two rewrites touch the same text, so they cannot be applied
/// independently.
fn combine_rewrites(original: &str, rewrites: &[&str]) -> Option<String> {
    let mut edits = rewrites
        .iter()
        .map(|rewritten| rewrite_edit(original, rewritten))
        .collect::<Vec<_>>();
    edits.sort_by_key(|(span, _)| (span.start, span.end));
    if edits
        .windows(2)
        .any(|pair| pair[0].0.end > pair[1].0.start || pair[0].0 == pair[1].0)
    {
        return None;
    }
    let mut combined = String::with_capacity(original.len());
    let mut cursor = 0;
    for (span, replacement) in edits {
        combined.push_str(&original[cursor..span.start]);
        combined.push_str(replacement);
        cursor = span.end;
    }
    combined.push_str(&original[cursor..]);
    Some(combined)
}

fn verify_rewrite_in_session(
    worker: &mut AuditSessionWorker,
    claim: &str,
    rewritten_container: &str,
    limits: &AuditLimits,
    deadline: Instant,
) -> Result<PhaseCost, String> {
    let click_source =
        rewritten_click_source(&worker.source, rewritten_container).map_err(|error| {
            format!("expanded proof container did not parse (report this as a bug): {error}")
        })?;
    let position = claim_source_position_for_source(&worker.source, &click_source, claim)?;
    worker.verify(
        &click_source,
        position,
        limits.verification.within(deadline)?,
    )
}

/// Verifies the rewrites of one claim's sites in the retained session.
///
/// Verifying each site's rewrite alone runs the whole claim once per site.
/// The rewrites of one claim are disjoint edits of one proof, so they are
/// applied together and the claim is verified once. Only when that fails, or
/// two edits overlap, is each rewrite verified alone, which names the site
/// whose rewrite fails; `Err` carries the failing sites by position in
/// `rewrites`.
fn verify_claim_rewrites(
    worker: &mut AuditSessionWorker,
    claim: &str,
    rewrites: &[&str],
    limits: &AuditLimits,
    deadline: Instant,
) -> Result<PhaseCost, Vec<(usize, String)>> {
    let original = worker.source.container_source.clone();
    let combined_failure = match combine_rewrites(&original, rewrites) {
        Some(combined) => {
            match verify_rewrite_in_session(worker, claim, &combined, limits, deadline) {
                Ok(cost) => return Ok(cost),
                Err(message) if message == RUN_LIMIT_EXHAUSTED => return Err(vec![(0, message)]),
                Err(message) => Some(message),
            }
        }
        None => None,
    };
    if !worker.is_alive() {
        return Err(vec![(
            0,
            combined_failure.unwrap_or_else(|| "the verification session stopped".to_string()),
        )]);
    }
    let mut total = PhaseCost {
        work: 0,
        elapsed: Duration::ZERO,
    };
    let mut failures = Vec::new();
    for (index, rewritten) in rewrites.iter().enumerate() {
        match verify_rewrite_in_session(worker, claim, rewritten, limits, deadline) {
            Ok(cost) => {
                total.work += cost.work;
                total.elapsed += cost.elapsed;
            }
            Err(message) => {
                let stop = message == RUN_LIMIT_EXHAUSTED || !worker.is_alive();
                failures.push((index, message));
                if stop {
                    break;
                }
            }
        }
    }
    match (failures.is_empty(), combined_failure) {
        (true, None) => Ok(total),
        (true, Some(message)) => Err(vec![(
            0,
            format!(
                "each of the claim's {} rewrites verifies alone, but they do not verify \
                 together: {message}",
                rewrites.len()
            ),
        )]),
        (false, _) => Err(failures),
    }
}

fn cold_verify(
    source: &str,
    original: &AuditSource,
    claim_label: &str,
    limit: PhaseLimit,
    label: &str,
) -> Result<PhaseCost, String> {
    let ((), cost) = run_phase(label, limit, || {
        let rewritten_click_source = rewritten_click_source(original, source)?;
        verify_rewritten_with_inputs(original, claim_label, &rewritten_click_source)
    })?;
    Ok(cost)
}

struct ColdReplay {
    cost: PhaseCost,
    claim_elapsed: Duration,
}

fn cold_verify_expansion(
    expanded: &str,
    original: &AuditSource,
    claim: &str,
    limit: PhaseLimit,
    complete_rewrite: bool,
) -> Result<ColdReplay, String> {
    let (((), claim_elapsed), cost) = run_phase("expanded proof-unit verification", limit, || {
        let source = rewritten_click_source(original, expanded)?;
        // The rewrite keeps the claim but may move where it is written, so
        // the selection names the claim as the rewritten source writes it.
        let rewritten_claim = claim_in_rewritten(original, &source, claim)?;
        click::surface::check_audit_claim(rewritten_claim.as_str(), complete_rewrite, || {
            verify_rewritten_claim(original, &source, rewritten_claim.as_str())
        })
    })
    .map_err(|error| audit_phase_error("cold replay", error))?;
    Ok(ColdReplay {
        cost,
        claim_elapsed,
    })
}

fn claim_audit_report(
    phases: String,
    original: Result<PhaseCost, String>,
    expanded: PhaseCost,
    performance_slack: usize,
) -> ClaimAuditReport {
    let (original, work_increase) = match original {
        Ok(original) => {
            let increase = (expanded.work > original.work.saturating_mul(2)
                && expanded.work > original.work.saturating_add(performance_slack))
            .then(|| {
                format!(
                    "work increased from {} to {} units after expansion (informational)",
                    original.work, expanded.work
                )
            });
            (original.to_string(), increase)
        }
        Err(error) => (
            format!("unavailable ({})", error.lines().next().unwrap_or_default()),
            None,
        ),
    };
    ClaimAuditReport {
        detail: format!("{phases}, cold original {original}, cold rewritten {expanded}"),
        work_increase,
    }
}

fn proof_speed(
    source: &AuditSource,
    rewritten: &str,
    claim: &str,
    elapsed: Duration,
    limit: PhaseLimit,
) -> String {
    let size = run_phase("proof size reporting", limit, || {
        let claim = claim_in_rewritten(source, rewritten, claim)?;
        let claim = claim.as_str();
        let inputs = source.inputs.program_inputs();
        let index = match &source.project {
            Some(project) => ProofSourceIndex::for_project(
                &project.with_entry_source(rewritten.to_string()),
                &inputs,
            ),
            None => ProofSourceIndex::for_sidecar(rewritten, &inputs),
        };
        index
            .and_then(|index| index.written_proof_lines(claim))
            .map_err(|error| error.report())
    });
    let Ok((lines, _)) = size else {
        return ", proof size and speed unavailable".into();
    };
    let rate = lines as f64 / elapsed.as_secs_f64();
    if lines == 0 || !rate.is_finite() {
        format!(", {lines} written proof lines")
    } else {
        let target = if rate >= 700.0 {
            "good"
        } else if rate >= 300.0 {
            "acceptable"
        } else {
            "below target"
        };
        format!(", {lines} written proof lines, {rate:.0} lines/s ({target}, informational)")
    }
}

#[cfg(test)]
fn expand_location(location: &str) -> Result<String, String> {
    let (click_path, line, column) = cli::parse_source_location(location)?;
    let source = load_audit_source(&click_path)?;
    expand_location_with_source_parts(&click_path, &source, line, column)
}

#[cfg(test)]
fn expand_location_with_source_parts(
    click_path: &Path,
    source: &AuditSource,
    line: usize,
    column: usize,
) -> Result<String, String> {
    let click_line = if let Some(mdtest) = &source.mdtest {
        mdtest.click_line(line)?
    } else if line > 0 && line <= source.click_source.lines().count() {
        line
    } else {
        return Err(format!(
            "line {line} is outside the proof container's Click source"
        ));
    };
    let expanded_click = match (&source.project, &source.inputs) {
        (Some(project), inputs) => {
            expand_project_tactic_source_at(project, &inputs.program_inputs(), click_line, column)
        }
        (None, VerificationInput::Bundle(sources)) => expand_c_tactic_source_at(
            &source.click_source,
            &source_refs(sources),
            click_line,
            column,
        ),
        (None, VerificationInput::Prepared(imports)) => {
            expand_c_prepared_tactic_source_at(&source.click_source, imports, click_line, column)
        }
        (None, VerificationInput::PreparedProgram(import)) => {
            expand_program_prepared_tactic_source_at(
                &source.click_source,
                import,
                click_line,
                column,
            )
        }
    }
    .map_err(|error| error.report())?;
    if looks_like_mdtest(click_path) {
        source
            .mdtest
            .as_ref()
            .expect("markdown audit sources retain their parsed container")
            .replace_click_source(&source.container_source, &expanded_click)
    } else {
        Ok(expanded_click)
    }
}

/// Verifies the audited proof unit of a rewritten sidecar through the normal
/// targeted entry point,
/// resolving its C sources relative to the original on-disk sidecar path.
/// The unit is re-located by claim (its first tactic source) because the
/// rewrite moves source positions.
fn verify_rewritten_with_inputs(
    source: &AuditSource,
    claim_label: &str,
    rewritten_click_source: &str,
) -> Result<(), String> {
    let rewritten_claim = claim_in_rewritten(source, rewritten_click_source, claim_label)?;
    verify_rewritten_claim(source, rewritten_click_source, rewritten_claim.as_str())
}

/// Verifies `rewritten_click_source` at `rewritten_claim`, the claim as the
/// rewritten source names it.
fn verify_rewritten_claim(
    source: &AuditSource,
    rewritten_click_source: &str,
    rewritten_claim: &str,
) -> Result<(), String> {
    let position = claim_source_position_in(source, rewritten_click_source, rewritten_claim)?;
    match (&source.project, &source.inputs) {
        (Some(project), inputs) => verify_project_at(
            &project.with_entry_source(rewritten_click_source.to_string()),
            &inputs.program_inputs(),
            position.line,
            position.column,
        ),
        (None, inputs) => verify_sources_at(
            rewritten_click_source,
            &inputs.program_inputs(),
            position.line,
            position.column,
        ),
    }
    .map(|_| ())
    .map_err(|error| error.report())
}

#[cfg(test)]
fn claim_source_position(
    source: &AuditSource,
    claim_label: &str,
) -> Result<SourcePosition, String> {
    claim_source_position_for_source(source, &source.click_source, claim_label)
}

fn claim_source_position_for_source(
    source: &AuditSource,
    click_source: &str,
    claim_label: &str,
) -> Result<SourcePosition, String> {
    // A rewrite keeps the claim but may move where it is written.
    if click_source == source.click_source {
        return claim_source_position_in(source, click_source, claim_label);
    }
    let translated = claim_in_rewritten(source, click_source, claim_label)?;
    claim_source_position_in(source, click_source, translated.as_str())
}

/// The claim `claim_label` of `source` as the rewritten `click_source`
/// names it: the claim with the same owner and role there.
fn claim_in_rewritten(
    source: &AuditSource,
    click_source: &str,
    claim_label: &str,
) -> Result<click::surface::ClaimId, String> {
    claim_in_rewritten_source(
        source.project.as_ref(),
        &source.click_source,
        click_source,
        &source.inputs.program_inputs(),
        claim_label,
    )
    .map_err(|error| {
        format!(
            "could not locate `{claim_label}` in the rewritten sidecar: {}",
            error.report()
        )
    })
}

fn claim_source_position_in(
    source: &AuditSource,
    click_source: &str,
    claim_label: &str,
) -> Result<SourcePosition, String> {
    let Some(project) = &source.project else {
        return claim_source_position_for_inputs(click_source, &source.inputs, claim_label);
    };
    let position = project_tactic_source_position(
        &project.with_entry_source(click_source.to_string()),
        &source.inputs.program_inputs(),
        claim_label,
        0,
    );
    position.map_err(|error| {
        format!(
            "could not locate `{claim_label}` in the rewritten sidecar: {}",
            error.report()
        )
    })
}

fn claim_source_position_for_inputs(
    click_source: &str,
    inputs: &VerificationInput,
    claim_label: &str,
) -> Result<SourcePosition, String> {
    let position = tactic_source_position(click_source, &inputs.program_inputs(), claim_label, 0);
    position.map_err(|error| {
        format!(
            "could not locate `{claim_label}` in the rewritten sidecar: {}",
            error.report()
        )
    })
}

fn rewritten_click_source(source: &AuditSource, rewritten: &str) -> Result<String, String> {
    if source.mdtest.is_some() {
        let mdtest = cli::parse_mdtest(&PathBuf::from("<expanded>"), rewritten)?;
        mdtest
            .click_source
            .ok_or_else(|| "expanded proof container has no ```click block".to_string())
    } else {
        Ok(rewritten.to_string())
    }
}

#[path = "click-audit/lowering.rs"]
mod lowering;

#[cfg(test)]
#[path = "click-audit/tests.rs"]
mod tests;
