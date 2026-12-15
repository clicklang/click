use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use click::cli::{
    self, RunLimits, VerificationInput, containing_directory, looks_like_mdtest, parse_duration,
    parse_source_line_location, prepare_mdtest_inputs, read_lone_sidecar_inputs, read_mdtest,
    read_mdtest_click_project, source_refs,
};
use click::surface::{
    ClickProject, SmartTacticCandidate, SmartTacticSelectionError,
    expand_c_prepared_tactic_source_at, expand_c_tactic_source_at,
    expand_program_prepared_tactic_source_at, expand_project_tactic_source_at,
    project_select_smart_tactic, project_tactic_source_position, tactic_source_position,
    verify_project_at, verify_sources_at,
};

const USAGE: &str = "usage: click expand [--work-limit <UNITS>] [--time-limit <DURATION>] [--output <PATH> | --in-place] <sidecar.click|mdtest.md>:<line>[:<column>]\n       click expand --claim <PATH:LINE[:COLUMN]|program.termination> [--work-limit <UNITS>] [--time-limit <DURATION>] [--output <PATH> | --in-place] <sidecar.click|mdtest.md>\n\n--claim selects a claim by its name, the position its keyword is written at, or by any line its clause or proof covers. Expansion is checked before output. Whole-claim expansions are checked with proof search disabled. With --output, write the rewrite beside the input. With --in-place, atomically replace the input after targeted verification succeeds.\n\nGenerating the expansion and checking it each have their own deterministic budget of --work-limit units (default 50000000, `click verify`'s), beside every tactic's own work budget; a budget that runs out names its phase. --time-limit (default 10m) is only a wall-clock crash-containment bound for a hung or CPU-starved run, not a verdict about the proof.";

#[derive(Clone, Debug, Eq, PartialEq)]
struct Arguments {
    click_path: PathBuf,
    selection: Selection,
    limits: RunLimits,
    output: Option<PathBuf>,
    in_place: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Selection {
    /// A source location; without a column the line must start exactly one
    /// smart tactic.
    Tactic {
        line: usize,
        column: Option<usize>,
    },
    Claim(String),
}

pub(crate) fn entry_with(arguments: impl IntoIterator<Item = String>) -> Result<(), String> {
    let raw = arguments.into_iter().collect::<Vec<_>>();
    if matches!(raw.as_slice(), [argument] if argument == "--help" || argument == "-h") {
        println!("{USAGE}");
        return Ok(());
    }
    let arguments = parse_arguments(raw)?;
    cli::with_phased_run_limits("click expand", arguments.limits, || {
        let expanded = run_bounded(&arguments)?;
        check_expansion_deadline("writing the verified expansion")?;
        let destination = if arguments.in_place {
            Some(arguments.click_path.as_path())
        } else {
            arguments.output.as_deref()
        };
        if let Some(destination) = destination {
            atomic_replace(destination, expanded.as_bytes())
        } else {
            print!("{expanded}");
            Ok(())
        }
    })
}

fn parse_arguments(arguments: impl IntoIterator<Item = String>) -> Result<Arguments, String> {
    let mut positional = Vec::new();
    let mut time_limit = None;
    let mut work_limit = None;
    let mut output = None;
    let mut in_place = false;
    let mut claim = None;
    let mut parse_options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if parse_options && argument == "--" {
            parse_options = false;
        } else if !parse_options {
            positional.push(argument);
        } else if argument == "--output" {
            if output.is_some() {
                return Err("`--output` may only be supplied once".to_string());
            }
            output =
                Some(PathBuf::from(arguments.next().ok_or_else(|| {
                    format!("missing path after `--output`\n{USAGE}")
                })?));
        } else if argument == "--in-place" {
            in_place = true;
        } else if argument == "--time-limit" {
            if time_limit.is_some() {
                return Err("`--time-limit` may only be supplied once".to_string());
            }
            let duration = arguments
                .next()
                .ok_or_else(|| format!("missing duration after `--time-limit`\n{USAGE}"))?;
            time_limit = Some(parse_duration(&duration)?);
        } else if argument == "--work-limit" {
            if work_limit.is_some() {
                return Err("`--work-limit` may only be supplied once".to_string());
            }
            let units = arguments
                .next()
                .ok_or_else(|| format!("missing unit count after `--work-limit`\n{USAGE}"))?;
            work_limit = Some(cli::parse_work_limit(&units)?);
        } else if argument == "--claim" {
            if claim.is_some() {
                return Err("`--claim` may only be supplied once".to_string());
            }
            claim = Some(
                arguments
                    .next()
                    .map(|claim| click::surface::strip_printed_owner(&claim).to_string())
                    .ok_or_else(|| format!("missing claim after `--claim`\n{USAGE}"))?,
            );
        } else if argument.starts_with('-') {
            return Err(format!("unknown option `{argument}`\n{USAGE}"));
        } else {
            positional.push(argument);
        }
    }
    let (click_path, selection) = match (claim, positional.as_slice()) {
        (Some(claim), [path]) => (PathBuf::from(path), Selection::Claim(claim)),
        (None, [location]) => {
            let (path, line, column) = parse_source_line_location(location)?;
            (path, Selection::Tactic { line, column })
        }
        _ => return Err(USAGE.to_string()),
    };
    if in_place && output.is_some() {
        return Err("`--output` and `--in-place` cannot be combined".to_string());
    }
    Ok(Arguments {
        click_path,
        selection,
        limits: RunLimits {
            work: work_limit.unwrap_or(RunLimits::expand().work),
            time: time_limit.unwrap_or(RunLimits::expand().time),
        },
        output,
        in_place,
    })
}

#[cfg(test)]
fn run(arguments: &Arguments) -> Result<String, String> {
    cli::with_phased_run_limits("click expand", arguments.limits, || run_bounded(arguments))
}

fn run_bounded(arguments: &Arguments) -> Result<String, String> {
    if let Some(output) = &arguments.output {
        check_output_directory(&arguments.click_path, output)?;
    }
    if looks_like_mdtest(&arguments.click_path) {
        return run_mdtest(arguments);
    }
    let click_source = fs::read_to_string(&arguments.click_path).map_err(|error| {
        format!(
            "failed to read `{}`: {error}",
            arguments.click_path.display()
        )
    })?;
    let (project, inputs, selected) = generate_expansion(arguments.limits.work, || {
        let (project, inputs) = read_lone_sidecar_inputs(&arguments.click_path, &click_source)?;
        if let Some(output) = &arguments.output {
            check_sidecar_output(&arguments.click_path, output, &inputs)?;
        }
        let selected = expand_selection(
            Some(&project),
            &click_source,
            &inputs,
            &arguments.selection,
            &SelectionReport {
                path: &arguments.click_path,
                line_offset: 0,
            },
        )?;
        Ok((project, inputs, selected))
    })?;
    verified_expansion(Some(&project), &click_source, selected, &inputs, arguments)
}

fn check_output_directory(input: &Path, output: &Path) -> Result<(), String> {
    let input_dir = containing_directory(input);
    let output_dir = containing_directory(output);
    let canonical_directory = |directory: &Path| {
        fs::canonicalize(directory).map_err(|error| {
            format!(
                "failed to resolve directory `{}`: {error}",
                directory.display()
            )
        })
    };
    if canonical_directory(input_dir)? != canonical_directory(output_dir)? {
        return Err(format!(
            "`--output` must be in the input's directory `{}`, got `{}`",
            input_dir.display(),
            output.display()
        ));
    }
    Ok(())
}

fn check_sidecar_output(
    input: &Path,
    output: &Path,
    inputs: &VerificationInput,
) -> Result<(), String> {
    if inputs.is_prepared() && output.file_name() != input.file_name() {
        return Err(
            "use `--in-place` to write an expansion of a prepared import sidecar".to_string(),
        );
    }
    let name = output
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| format!("output path `{}` has no valid filename", output.display()))?;
    let config = output.with_file_name(format!("{name}.import.json"));
    match fs::symlink_metadata(&config) {
        Ok(_) => Err(cli::per_sidecar_config_refusal(&config)),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!("failed to inspect `{}`: {error}", config.display())),
    }
}

/// Expands a tactic inside an mdtest's ```click block. The location is given
/// in `.md` file coordinates — the same coordinates `click profile` reports —
/// and the output is the whole markdown file with the block's body replaced,
/// so the same redirect workflow as sidecar expansion applies.
fn run_mdtest(arguments: &Arguments) -> Result<String, String> {
    let markdown = fs::read_to_string(&arguments.click_path).map_err(|error| {
        format!(
            "failed to read `{}`: {error}",
            arguments.click_path.display()
        )
    })?;
    let mdtest = read_mdtest(&arguments.click_path)?;
    let click_source = mdtest.click_source.as_deref().ok_or_else(|| {
        format!(
            "mdtest `{}` has no ```click block",
            arguments.click_path.display()
        )
    })?;
    let (project, inputs, selected) = generate_expansion(arguments.limits.work, || {
        let inputs = prepare_mdtest_inputs(&mdtest)?;
        let project = Some(read_mdtest_click_project(
            &arguments.click_path,
            &mdtest,
            click_source,
        )?);
        let selection = match &arguments.selection {
            Selection::Tactic { line, column } => Selection::Tactic {
                line: mdtest.click_line(*line)?,
                column: *column,
            },
            Selection::Claim(claim) => Selection::Claim(claim.clone()),
        };
        let location = SelectionReport {
            path: &arguments.click_path,
            line_offset: mdtest.click_start_line.saturating_sub(1),
        };
        let selected = expand_selection(
            project.as_ref(),
            click_source,
            &inputs,
            &selection,
            &location,
        )?;
        Ok((project, inputs, selected))
    })?;
    let expanded =
        verified_expansion(project.as_ref(), click_source, selected, &inputs, arguments)?;
    mdtest.replace_click_source(&markdown, &expanded)
}

/// How a selection failure names file positions: the input path, and the
/// line of the input file where the Click source's first line sits.
struct SelectionReport<'a> {
    path: &'a Path,
    line_offset: usize,
}

impl SelectionReport<'_> {
    fn describe(
        &self,
        line: usize,
        column: Option<usize>,
        error: SmartTacticSelectionError,
    ) -> String {
        let location = |line: usize, column: Option<usize>| {
            let line = line + self.line_offset;
            column.map_or_else(
                || format!("{}:{line}", self.path.display()),
                |column| format!("{}:{line}:{column}", self.path.display()),
            )
        };
        let mut message = format!("{}: {}", location(line, column), error.reason);
        for candidate in &error.candidates {
            message.push_str(&format!(
                "\n  {} `{}` in `{}`",
                location(candidate.position.line, Some(candidate.position.column)),
                candidate.tactic_name,
                candidate.claim_label
            ));
        }
        message
    }
}

struct SelectedExpansion {
    claim: String,
    source: String,
    whole_claim: bool,
}

fn expand_selection(
    project: Option<&ClickProject>,
    click_source: &str,
    inputs: &VerificationInput,
    selection: &Selection,
    report: &SelectionReport<'_>,
) -> Result<SelectedExpansion, String> {
    match selection {
        Selection::Tactic { line, column } => {
            let selected = select_smart_tactic(project, click_source, inputs, *line, *column)
                .map_err(|error| report.describe(*line, *column, error))?;
            let claim = selected.claim_label;
            let (line, column) = (&selected.position.line, &selected.position.column);
            let expanded = match (project, inputs) {
                (Some(project), _) => expand_project_tactic_source_at(
                    project,
                    &inputs.program_inputs(),
                    *line,
                    *column,
                ),
                (None, VerificationInput::Bundle(sources)) => {
                    expand_c_tactic_source_at(click_source, &source_refs(sources), *line, *column)
                }
                (None, VerificationInput::Prepared(imports)) => {
                    expand_c_prepared_tactic_source_at(click_source, imports, *line, *column)
                }
                (None, VerificationInput::PreparedProgram(import)) => {
                    expand_program_prepared_tactic_source_at(click_source, import, *line, *column)
                }
            }
            .map_err(|error| {
                format!(
                    "{}\nOriginal tactic `{}` at {}:{}:{}",
                    error.report(),
                    selected.tactic_name,
                    report.path.display(),
                    line + report.line_offset,
                    column,
                )
            })?;
            Ok(SelectedExpansion {
                claim,
                source: expanded,
                whole_claim: false,
            })
        }

        Selection::Claim(requested) => {
            // `--claim FILE:LINE[:COLUMN]` names the claim covering that line;
            // a claim's printed name is the position of its keyword.
            let claim = match cli::claim_at_argument(
                requested,
                report.path,
                report.line_offset,
                project,
                click_source,
                inputs,
                click::surface::ClaimLocationScope::Innermost,
            ) {
                Some(selected) => selected?.label.as_str().to_string(),
                None => requested.clone(),
            };
            // A loop phase proved inside a claim's proof script is checked
            // by verifying that claim.
            let expansion = click::surface::expand_claim_by_label(
                project,
                click_source,
                &inputs.program_inputs(),
                &claim,
            )
            .map_err(|error| {
                format!(
                    "{}\nOriginal selection `{requested}` in `{}`",
                    error.report(),
                    report.path.display()
                )
            })?;
            // A loop phase inside its owner's proof rewrites only part of
            // that proof. Compare resolved labels even for FILE:LINE input.
            Ok(SelectedExpansion {
                whole_claim: claim == expansion.proof_unit,
                claim: expansion.proof_unit,
                source: expansion.source,
            })
        }
    }
}

/// The generation phase: reading the inputs, selecting the tactic and
/// generating its certificate, under its own work budget
/// ([`cli::within_phase_work_limit`]).
fn generate_expansion<R>(
    work: usize,
    operation: impl FnOnce() -> Result<R, String>,
) -> Result<R, String> {
    cli::within_phase_work_limit(GENERATION_PHASE, work, || {
        let (result, events) = click::instrumentation::collect(operation);
        if click::instrumentation::deadline_exceeded() {
            return phase_verdict(Err(expansion_limit_error(
                "generating the selected tactic certificate",
                &events,
            )));
        }
        result
    })
}

/// A phase's result, read inside the phase: a failure after its own work
/// budget ran out is a work-limit verdict, as `click verify` reports one.
fn phase_verdict<R>(result: Result<R, String>) -> Result<R, String> {
    match result {
        Err(message)
            if click::instrumentation::run_work_exhaustion().is_some()
                && !message.starts_with("work limit reached:") =>
        {
            Err(format!("work limit reached:\n  {message}"))
        }
        result => result,
    }
}

/// The phases of `click expand`, each with its own `--work-limit` budget.
const GENERATION_PHASE: &str = "expansion generation";
const CHECKING_PHASE: &str = "expansion check";

fn check_expansion_deadline(stage: &str) -> Result<(), String> {
    if click::instrumentation::deadline_exceeded() {
        Err(format!(
            "expansion stopped while {stage}: {}",
            click::instrumentation::deadline_context()
        ))
    } else {
        Ok(())
    }
}

/// Why expansion stopped at `stage`: the deterministic whole-run work
/// budget, whose message names what was running, or the crash-containment
/// bound, named with the work it interrupted.
fn expansion_limit_error(
    stage: &str,
    events: &[click::instrumentation::VerificationEvent],
) -> String {
    let interrupted = events.iter().rev().find_map(|event| match event {
        click::instrumentation::VerificationEvent::DeadlineExceeded(
            click::instrumentation::ActiveVerificationWork::Tactic(tactic),
        ) => Some(format!(
            "tactic `{}` in `{}` (class {}, statement {}, source tactic {})",
            tactic.tactic_name,
            tactic.claim,
            tactic.class,
            tactic.statement_index,
            tactic.source_index
        )),
        click::instrumentation::VerificationEvent::DeadlineExceeded(
            click::instrumentation::ActiveVerificationWork::Phase(phase),
        ) => Some(format!("{phase} phase")),
        click::instrumentation::VerificationEvent::DeadlineExceeded(
            click::instrumentation::ActiveVerificationWork::Driver,
        ) => Some("verification driver".to_string()),
        _ => None,
    });
    match click::instrumentation::expired_containment_bound() {
        Some(limit) => format!(
            "expansion stopped while {stage} in {}, by {}",
            interrupted.unwrap_or_else(|| "verification driver".to_string()),
            click::instrumentation::containment_bound_description(limit)
        ),
        None => format!(
            "expansion stopped while {stage}: {}",
            click::instrumentation::deadline_context()
        ),
    }
}

fn select_smart_tactic(
    project: Option<&ClickProject>,
    click_source: &str,
    inputs: &VerificationInput,
    line: usize,
    column: Option<usize>,
) -> Result<SmartTacticCandidate, SmartTacticSelectionError> {
    match (project, inputs) {
        (Some(project), _) => {
            project_select_smart_tactic(project, &inputs.program_inputs(), line, column)
        }
        (None, inputs) => click::surface::select_smart_tactic(
            click_source,
            &inputs.program_inputs(),
            line,
            column,
        ),
    }
}

fn verified_expansion(
    project: Option<&ClickProject>,
    click_source: &str,
    selected: SelectedExpansion,
    inputs: &VerificationInput,
    arguments: &Arguments,
) -> Result<String, String> {
    let SelectedExpansion {
        claim,
        source: expanded,
        whole_claim,
    } = selected;
    // The checking phase: the generated proof must verify within its own
    // budget, whatever generating it cost.
    cli::within_phase_work_limit(CHECKING_PHASE, arguments.limits.work, || {
        phase_verdict(verify_expansion(
            project,
            click_source,
            &expanded,
            inputs,
            &claim,
            whole_claim,
        ))
    })
    .map_err(|error| {
        let path = arguments.click_path.display();
        let selection = match &arguments.selection {
            Selection::Claim(label) => format!("`{label}` in `{path}`"),
            Selection::Tactic { line, column } => match column {
                Some(column) => format!("`{path}:{line}:{column}` in `{claim}`"),
                None => format!("`{path}:{line}` in `{claim}`"),
            },
        };
        format!("{error}\nOriginal selection {selection}")
    })?;
    Ok(expanded)
}

/// Checks the expansion before it is written. A whole claim's expansion has
/// nothing smart left, so that claim is checked with proof search disabled
/// and so shown self-contained, while the proofs around it keep the closer
/// they were written against, as in `click audit`. A single site's
/// expansion leaves the claim's other steps and smart tactics, which still
/// use it.
fn verify_expansion(
    project: Option<&ClickProject>,
    original: &str,
    expanded: &str,
    inputs: &VerificationInput,
    claim: &str,
    whole_claim: bool,
) -> Result<(), String> {
    // The rewrite keeps the claim but may move where it is written.
    let (claim, events) = click::instrumentation::collect(|| {
        click::surface::claim_in_rewritten_source(
            project,
            original,
            expanded,
            &inputs.program_inputs(),
            claim,
        )
    });
    if click::instrumentation::deadline_exceeded() {
        return Err(expansion_limit_error(
            "checking the generated certificate",
            &events,
        ));
    }
    let claim = claim.map_err(|error| expansion_failure(original, expanded, error))?;
    let claim = claim.as_str();
    if whole_claim {
        click::surface::without_proof_search_for_claim(claim, || {
            verify_expansion_now(project, original, expanded, inputs, claim)
        })
    } else {
        verify_expansion_now(project, original, expanded, inputs, claim)
    }
}

fn verify_expansion_now(
    project: Option<&ClickProject>,
    original: &str,
    expanded: &str,
    inputs: &VerificationInput,
    claim: &str,
) -> Result<(), String> {
    let (result, events) =
        click::instrumentation::collect(|| verify_proof_unit(project, expanded, inputs, claim));
    if click::instrumentation::deadline_exceeded() {
        return Err(expansion_limit_error(
            "checking the generated certificate",
            &events,
        ));
    }
    result.map_err(|error| expansion_failure(original, expanded, error))
}

/// The message for an expansion whose generated proof does not check: a
/// stopped run as it stopped, otherwise a bug report naming where the
/// generated proof starts.
fn expansion_failure(original: &str, expanded: &str, error: click::surface::ClickError) -> String {
    if error.verification_stopped() {
        return error.report();
    }
    let start: usize = original
        .split_inclusive('\n')
        .zip(expanded.split_inclusive('\n'))
        .take_while(|(before, after)| before == after)
        .map(|(_, line)| line.len())
        .sum();
    let fragment: String = expanded[start..].chars().take(400).collect();
    format!(
        "expanded proof did not verify (report this as a bug)\nGenerated fragment starts with {fragment:?}\n{}",
        error.report()
    )
}

fn verify_proof_unit(
    project: Option<&ClickProject>,
    source: &str,
    inputs: &VerificationInput,
    claim: &str,
) -> Result<(), click::surface::ClickError> {
    let rewritten = project.map(|project| project.with_entry_source(source.to_string()));
    let position = match (&rewritten, inputs) {
        (Some(project), _) => {
            project_tactic_source_position(project, &inputs.program_inputs(), claim, 0)
        }
        (None, inputs) => tactic_source_position(source, &inputs.program_inputs(), claim, 0),
    }?;
    let result = match (&rewritten, inputs) {
        (Some(project), _) => verify_project_at(
            project,
            &inputs.program_inputs(),
            position.line,
            position.column,
        ),
        (None, inputs) => verify_sources_at(
            source,
            &inputs.program_inputs(),
            position.line,
            position.column,
        ),
    };
    result.map(|_| ())
}

static TEMP_SEQUENCE: AtomicU64 = AtomicU64::new(0);

fn atomic_replace(path: &Path, contents: &[u8]) -> Result<(), String> {
    let parent = containing_directory(path);
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("click-source");
    let sequence = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
    let temporary = parent.join(format!(
        ".{name}.click-expand-{}-{sequence}",
        std::process::id()
    ));
    let result = (|| {
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)
            .map_err(|error| format!("failed to create `{}`: {error}", temporary.display()))?;
        file.write_all(contents)
            .and_then(|_| file.sync_all())
            .map_err(|error| format!("failed to write `{}`: {error}", temporary.display()))?;
        fs::rename(&temporary, path).map_err(|error| {
            format!(
                "failed to atomically replace `{}` from `{}`: {error}",
                path.display(),
                temporary.display()
            )
        })
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use click::surface::c_tactic_source_position;
    use std::env;
    use std::time::Duration;

    /// The line and column of `text`, which must occur exactly once in
    /// `source`.
    #[track_caller]
    fn unique_position(source: &str, text: &str) -> (usize, usize) {
        let mut found = source.match_indices(text);
        let (offset, _) = found
            .next()
            .unwrap_or_else(|| panic!("`{text}` does not occur in the source"));
        assert!(
            found.next().is_none(),
            "`{text}` occurs more than once in the source; point at unique text"
        );
        let prefix = &source[..offset];
        let line = prefix.matches('\n').count() + 1;
        let column = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
        (line, column)
    }

    /// `FILE:LINE:COLUMN` at `text`, unique in the file at `path`: the
    /// `--claim` argument that selects the claim written there.
    #[track_caller]
    pub(super) fn claim_location(path: &Path, text: &str) -> String {
        let source = fs::read_to_string(path).unwrap();
        let (line, column) = unique_position(&source, text);
        format!("{}:{line}:{column}", path.display())
    }

    /// The claim written at `text`, unique in `source`, selected as
    /// `--claim FILE:LINE:COLUMN` selects it.
    #[track_caller]
    fn claim(source: &str, c_sources: &[(&str, &str)], text: &str) -> String {
        let (line, column) = unique_position(source, text);
        click::surface::claim_at(
            None,
            source,
            &click::surface::ProgramInputs::Bundle(c_sources.to_vec()),
            line,
            Some(column),
            click::surface::ClaimLocationScope::Innermost,
        )
        .unwrap_or_else(|error| panic!("`{text}`: {}", error.reason))
        .label
        .as_str()
        .to_string()
    }

    #[test]
    fn program_termination_claim_expands_and_rechecks() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/termination_ordinary_proof_steps.md");
        let arguments = parse_arguments(
            ["--claim", "program.termination", path.to_str().unwrap()].map(str::to_string),
        )
        .unwrap();
        let expanded = run(&arguments)
            .expect("ordinary termination certificate replays with implicit solving disabled");
        assert!(expanded.contains("termination by {"));
        assert!(expanded.contains("check_termination_component(\"caller\", normal)"));
    }

    #[test]
    fn implicit_program_termination_claim_expands_and_rechecks() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/point_aliases_in_have_and_step_until.md");
        let arguments = parse_arguments(
            ["--claim", "program.termination", path.to_str().unwrap()].map(str::to_string),
        )
        .unwrap();
        let expanded = run(&arguments).expect("implicit termination expands and replays");
        assert!(expanded.contains("termination by {"));
        assert!(expanded.contains("check_termination_component(\"same\", normal)"));
    }

    #[test]
    #[ignore = "nightly: 1.2s in the parallel gate"]
    fn symbolic_borrowed_range_expansion_rechecks_without_serializing_graph_ids() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/views_a_byte_range_makes_an_index_readable.md");
        // Each function states no claim, so its body-safety claim is named
        // at the function's name in the Click block.
        for text in [
            "read_byte(uint8 s[], int32 i, int32 n) {\n    requires",
            "read_byte_from(uint8 s[], int32 a, int32 b, int32 i) {\n    requires",
            "read_half(uint16 s[], int32 i, int32 n) {\n    requires",
        ] {
            let claim = claim_location(&path, text);
            let arguments =
                parse_arguments(["--claim", &claim, path.to_str().unwrap()].map(str::to_string))
                    .unwrap();
            let expanded =
                run(&arguments).expect("symbolic supplier evidence must expand and recheck");
            let parsed = click::cli::parse_mdtest(&path, &expanded).unwrap();
            let sources = source_refs(&parsed.c_sources);
            click::surface::verify_c_sources(parsed.click_source.as_deref().unwrap(), &sources)
                .expect("fresh ordinary verification must reconstruct supplier evidence");
        }
    }

    /// Generating this certificate and checking it each spend most of one
    /// verification's budget, so the expansion fits only because each phase
    /// has its own budget.
    #[test]
    #[ignore = "nightly: about 7.5 minutes in the test profile (66s in release); a 15,000-line certificate"]
    fn a_large_certificate_expands_within_separate_phase_budgets() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("examples/string-get-size/string_get_size.click");
        let arguments = parse_arguments(
            [
                "--claim",
                &claim_location(&path, "by {\n    have len as uint64 <= 2147483647u64"),
                path.to_str().unwrap(),
            ]
            .map(str::to_string),
        )
        .unwrap();
        assert_eq!(arguments.limits, RunLimits::expand());
        let expanded = run(&arguments).expect("generation and checking each fit their budget");
        assert!(expanded.lines().count() > 10_000);
    }

    #[test]
    fn cpp_mdtest_expansion_rechecks_the_imported_source() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("mdtests/cpp_scalar_catch.md");
        let arguments = parse_arguments(
            [
                "--claim",
                &claim_location(&path, "ensures result == 7;\n}"),
                path.to_str().unwrap(),
            ]
            .map(str::to_string),
        )
        .unwrap();
        let expanded = run(&arguments).expect("expand and reverify C++ mdtest");
        assert!(expanded.contains("outcomes {"));
        let parsed = click::cli::parse_mdtest(&path, &expanded).unwrap();
        assert_eq!(parsed.cpp_source.unwrap().filename, "caller.cpp");
    }

    #[test]
    #[ignore = "nightly: 0.8s in the parallel gate"]
    fn c_mdtest_expansion_sees_an_imported_local_module() {
        // `unmarked` is declared only in the imported `unmarked_count_lemmas.click`.
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/sweep_prefix_survives_its_endpoint_store.md");
        let arguments = parse_arguments(
            [
                "--claim",
                &claim_location(&path, "step();\n    step();\n    have 0 <= 0;"),
                path.to_str().unwrap(),
            ]
            .map(str::to_string),
        )
        .unwrap();
        let expanded = run(&arguments).expect("expand and reverify an importing C mdtest");
        assert!(expanded.contains("memory(visited[k])"), "{expanded}");
        assert!(expanded.contains("unmarked_frame("), "{expanded}");
    }

    #[test]
    fn resource_pattern_exit_solve_expansion_checks() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/resource_pattern_counts_cross_contracts.md");
        let mdtest = read_mdtest(&path).expect("fixture should parse");
        let click_source = mdtest
            .click_source
            .as_deref()
            .expect("fixture should have Click");
        let (line_index, line) = click_source
            .lines()
            .enumerate()
            .find(|(_, line)| *line == "    close();")
            .expect("fixture should contain an exit solve");
        let markdown_line = mdtest.click_start_line + line_index;
        let column = line.find("close()").unwrap() + 1;
        let selection = format!("{}:{markdown_line}:{column}", path.display());
        let arguments = parse_arguments([selection]).expect("fixture selection should parse");
        // Use the artifact loader so the C inputs survive both expansion and
        // certificate verification.
        let expanded = run(&arguments).expect("exit solve should generate a checked certificate");
        cli::parse_mdtest(&path, &expanded).expect("the expanded mdtest should parse");
    }

    #[test]
    fn parses_time_limit_before_or_after_positionals() {
        let before =
            parse_arguments(["--time-limit", "30s", "example.click:12:5"].map(str::to_string))
                .expect("leading time limit should parse");
        let after =
            parse_arguments(["example.click:12:5", "--time-limit", "30s"].map(str::to_string))
                .expect("trailing time limit should parse");

        assert_eq!(before, after);
        assert_eq!(before.limits.time, Duration::from_secs(30));
        assert_eq!(before.limits.work, RunLimits::expand().work);
        assert_eq!(before.output, None);
        assert!(!before.in_place);
        let default = parse_arguments(["example.click:12:5".to_string()])
            .expect("the default expansion should be bounded");
        assert_eq!(default.limits, RunLimits::expand());
        let work =
            parse_arguments(["--work-limit", "12,000", "example.click:12:5"].map(str::to_string))
                .expect("a work limit should parse");
        assert_eq!(work.limits.work, 12_000);
        assert_eq!(work.limits.time, RunLimits::expand().time);
    }

    #[test]
    fn reports_an_expired_expansion_deadline_directly() {
        let error = click::instrumentation::with_deadline(Duration::ZERO, || {
            check_expansion_deadline("checking a generated certificate")
        })
        .expect_err("an expired expansion deadline should fail directly");

        assert!(
            error.starts_with("expansion stopped while checking a generated certificate:")
                && error.contains("crash-containment bound")
                && error.contains("not a verdict about the proof"),
            "{error}"
        );
    }

    #[test]
    fn exhausted_command_deadline_writes_no_artifact() {
        let sequence = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let directory = env::temp_dir().join(format!(
            "click-expand-deadline-{}-{sequence}",
            std::process::id()
        ));
        fs::create_dir(&directory).unwrap();
        let c_source = "int32 identity(int32 x) { return x; }";
        let click_source = r#"verifying "identity.c";
int32 identity(int32 x) {
    ensures result == x;
}
"#;
        let click_path = directory.join("project.click");
        let output_path = directory.join("expanded.click");
        fs::write(directory.join("identity.c"), c_source).unwrap();
        fs::write(&click_path, click_source).unwrap();
        let position = c_tactic_source_position(
            click_source,
            &[("identity.c", c_source)],
            &claim(click_source, &[("identity.c", c_source)], "ensures"),
            0,
        )
        .unwrap();
        let location = format!(
            "{}:{}:{}",
            click_path.display(),
            position.line,
            position.column
        );

        let error = entry_with([
            "--time-limit".to_string(),
            "1ms".to_string(),
            "--output".to_string(),
            output_path.display().to_string(),
            location,
        ])
        .expect_err("an exhausted command deadline must fail before output");

        assert!(
            error.starts_with("timed out:\n  click expand was stopped after")
                && error.contains("1ms wall-clock crash-containment bound")
                && error.contains("not a verdict about the proof"),
            "{error}"
        );
        assert!(
            !output_path.exists(),
            "a failed expansion wrote an artifact"
        );
        assert_eq!(fs::read_to_string(&click_path).unwrap(), click_source);
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn translates_md_lines_into_the_click_block_and_rejects_outsiders() {
        let markdown = "# title\n\n```click\nproof p {\n  step;\n}\n```\n\ndone\n";
        let mdtest = click::cli::parse_mdtest(std::path::Path::new("t.md"), markdown)
            .expect("mdtest should parse");
        // Block body is md lines 4..6.
        assert_eq!(mdtest.click_line(4), Ok(1));
        assert_eq!(mdtest.click_line(5), Ok(2));
        assert_eq!(mdtest.click_line(6), Ok(3));
        assert!(mdtest.click_line(3).is_err());
        assert!(mdtest.click_line(7).is_err());
    }

    #[test]
    fn splices_the_expanded_block_back_into_the_markdown() {
        let markdown = "# title\n\n```click\nproof p {\n  step;\n}\n```\n\ndone\n";
        let mdtest = click::cli::parse_mdtest(std::path::Path::new("t.md"), markdown)
            .expect("mdtest should parse");
        let expanded = "proof p {\n  step one;\n  step two;\n}\n";
        assert_eq!(
            mdtest.replace_click_source(markdown, expanded).unwrap(),
            "# title\n\n```click\nproof p {\n  step one;\n  step two;\n}\n```\n\ndone\n"
        );
    }

    #[test]
    fn parses_source_location_with_colons_in_path() {
        let arguments = parse_arguments(
            ["volume:name/example.click:12:7", "--time-limit", "30s"].map(str::to_string),
        )
        .expect("source location should parse");

        assert_eq!(
            arguments.click_path,
            PathBuf::from("volume:name/example.click")
        );
        assert_eq!(
            arguments.selection,
            Selection::Tactic {
                line: 12,
                column: Some(7)
            }
        );
        assert_eq!(arguments.limits.time, Duration::from_secs(30));
    }

    #[test]
    fn claim_expansion_replays_checked_bounds_and_nested_conditionals() {
        let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/arithmetic_expression_float_bound_composition.md");
        let check = |path: &Path, claim: &str| {
            run(&parse_arguments([
                "--claim".to_string(),
                claim_location(path, claim),
                path.display().to_string(),
            ])?)
        };

        check(&fixture, "ensures true;\n}\n\nint32 double_twice(float").unwrap();
        let negative = check(
            &fixture,
            "ensures x / float32_from_bits(0xc0000000) <= float32_from_bits(0x40a00000)",
        )
        .unwrap();
        assert!(
            negative.contains("float32_divide_negative_upper"),
            "{negative}"
        );
        let negative_fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float_division_by_negative_literal.md");
        let negative_cast = check(&negative_fixture, "ensures true").unwrap();
        for law in [
            "float32_divide_negative_lower",
            "float32_divide_negative_upper",
        ] {
            assert!(negative_cast.contains(law), "{negative_cast}");
        }
        let division = check(
            &fixture,
            "ensures true;\n}\n\ntheorem negative_divisor_bound(x:",
        )
        .unwrap();
        for law in [
            "float32_divide_positive_lower",
            "float32_divide_positive_upper",
        ] {
            assert!(division.contains(law), "{division}");
        }
        check(&fixture, "ensures true;\n}\n\nint32 subtract_two(float").unwrap();

        let directory = tempfile::tempdir().unwrap();
        let written_normalize = directory.path().join("written_normalize.click");
        fs::write(
            &written_normalize,
            "theorem written() { ensures 1 == 1 by normalize(); }",
        )
        .unwrap();
        let written = check(&written_normalize, "ensures").unwrap_err();
        assert!(written.contains("`normalize()` was removed"), "{written}");

        let double_division = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float64_division_by_literal.md");
        check(
            &double_division,
            "ensures x / float64_from_bits(0xc000000000000000u64)\n        <=",
        )
        .unwrap();
        for (claim, sign) in [
            ("ensures true;\n}\n\nint32", "positive"),
            ("ensures true;\n}\n\ntheorem", "negative"),
        ] {
            let expanded = check(&double_division, claim).unwrap();
            for bound in ["lower", "upper"] {
                assert!(
                    expanded.contains(&format!("float64_divide_{sign}_{bound}")),
                    "{claim}: {expanded}"
                );
            }
        }

        let negative_multiplication = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float32_negative_literal_multiplication.md");
        check(
            &negative_multiplication,
            "ensures x * float32_from_bits(0xc0000000) <= float32_from_bits(0x41a00000)",
        )
        .unwrap();
        for (claim, side) in [
            ("ensures true;\n}\n\nint32", ""),
            ("ensures true;\n}\n\ntheorem", "right_"),
        ] {
            let expanded = check(&negative_multiplication, claim).unwrap();
            for bound in ["lower", "upper"] {
                assert!(
                    expanded.contains(&format!("float32_scale_negative_{side}{bound}")),
                    "{claim}: {expanded}"
                );
            }
        }

        let double_scaling = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float64_multiplication_by_literal.md");
        check(
            &double_scaling,
            "ensures x * float64_from_bits(0x4000000000000000u64)\n        <=",
        )
        .unwrap();
        for (claim, law) in [
            ("ensures true;\n}\n\nint32 positive_right(double", "scale_"),
            (
                "ensures true;\n}\n\nint32 negative_left(double",
                "scale_right_",
            ),
            (
                "ensures true;\n}\n\nint32 negative_right(double",
                "scale_negative_",
            ),
            ("ensures true;\n}\n\ntheorem", "scale_negative_right_"),
        ] {
            let expanded = check(&double_scaling, claim).unwrap();
            for bound in ["lower", "upper"] {
                assert!(
                    expanded.contains(&format!("float64_{law}{bound}")),
                    "{claim}: {expanded}"
                );
            }
        }

        let nonzero = directory.path().join("nonzero.click");
        fs::write(
            &nonzero,
            r#"theorem unsigned_nonzero(x: uint64) {
    requires 0u64 < x;
    ensures x != 0u64 by close();
}
theorem signed_nonzero(x: int64) {
    requires x > 0i64;
    ensures 0i64 != x by close();
}
"#,
        )
        .unwrap();
        for claim in ["ensures x != 0u64", "ensures 0i64 != x"] {
            let expanded = check(&nonzero, claim).unwrap();
            assert!(expanded.contains("rewrite("), "{claim}: {expanded}");
            assert!(!expanded.contains("contradiction("), "{claim}: {expanded}");
        }

        let strict_scale = directory.path().join("strict_scale.click");
        fs::write(
            &strict_scale,
            r#"theorem strict_double_product(x: double) {
    requires x > float64_from_bits(0xc024000000000000u64);
    ensures x * float64_from_bits(0x4000000000000000u64)
        >= float64_from_bits(0xc034000000000000u64) by close();
}
theorem strict_float_quotient(x: float) {
    requires x < float32_from_bits(0x41200000);
    ensures x / float32_from_bits(0xc0000000) >= float32_from_bits(0xc0a00000) by close();
}
"#,
        )
        .unwrap();
        for (claim, weakening, scaling) in [
            (
                "ensures x * float64_from_bits(0x4000000000000000u64)",
                "float64_lt_to_le",
                "float64_scale_right_lower",
            ),
            (
                "ensures x / float32_from_bits(0xc0000000) >= float32_from_bits(0xc0a00000)",
                "float32_lt_to_le",
                "float32_divide_negative_lower",
            ),
        ] {
            let expanded = check(&strict_scale, claim).unwrap();
            assert!(
                expanded.contains(weakening) && expanded.contains(scaling),
                "{claim}: {expanded}"
            );
        }

        let strict_sum = directory.path().join("strict_sum.click");
        fs::write(
            &strict_sum,
            r#"theorem strict_sum(x: double) {
    requires x > float64_from_bits(0xc024000000000000u64);
    ensures x + float64_from_bits(0x4000000000000000u64)
        >= float64_from_bits(0xc020000000000000u64) by close();
}
theorem mixed_sum(x: float, y: float) {
    requires x < float32_from_bits(0x3f800000);
    requires y <= float32_from_bits(0x40000000);
    ensures x + y <= float32_from_bits(0x40400000) by close();
}
theorem two_strict_bounds(x: double, y: double) {
    requires x > float64_from_bits(0xc024000000000000u64);
    requires y > float64_from_bits(0x4000000000000000u64);
    ensures x + y >= float64_from_bits(0xc020000000000000u64) by close();
}
theorem adjacent_needed(x: float, y: float) {
    requires x > float32_from_bits(0x3f800000);
    requires y >= float32_from_bits(0);
    ensures x + y > float32_from_bits(0x3f800000) by close();
}
theorem rounding_can_merge(x: float) {
    requires x > float32_from_bits(0);
    ensures x + float32_from_bits(0x3f800000) > float32_from_bits(0x3f800000) by close();
}
"#,
        )
        .unwrap();
        for (claim, weakening, addition, weakened_bounds) in [
            (
                "ensures x + float64_from_bits(0x4000000000000000u64)",
                "float64_lt_to_le",
                "float64_add_lower",
                1,
            ),
            (
                "ensures x + y <= float32_from_bits(0x40400000)",
                "float32_lt_to_le",
                "float32_add_upper",
                1,
            ),
            (
                "ensures x + y >= float64_from_bits(0xc020000000000000u64)",
                "float64_lt_to_le",
                "float64_add_lower",
                2,
            ),
        ] {
            let expanded = check(&strict_sum, claim).unwrap();
            assert_eq!(
                expanded.matches(weakening).count(),
                weakened_bounds,
                "{claim}: {expanded}"
            );
            assert!(expanded.contains(addition), "{claim}: {expanded}");
        }
        let adjacent = check(&strict_sum, "ensures x + y > float32_from_bits(0x3f800000)").unwrap();
        assert!(adjacent.contains("0x3f800001"), "{adjacent}");
        assert!(adjacent.contains("float32_add_lower"), "{adjacent}");
        let rounded = check(
            &strict_sum,
            "ensures x + float32_from_bits(0x3f800000) > float32_from_bits(0x3f800000)",
        )
        .unwrap_err();
        assert!(rounded.contains("unsuccessful search"), "{rounded}");

        let strict_cast = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float_addition_with_strict_input_bounds.md");
        let expanded = check(&strict_cast, "ensures").unwrap();
        for name in ["float64_add_lower", "float64_add_upper"] {
            assert!(expanded.contains(name), "{expanded}");
        }

        let strict_products = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float_interval_proofs_from_strict_bounds.md");
        for (claim, law) in [
            (
                "ensures x * x < float64_from_bits(0x4010000000000000u64)",
                "float64_square_interval",
            ),
            (
                "ensures x * y > float64_from_bits(0x3ff0000000000000u64)",
                "float64_positive_product_lower",
            ),
            (
                "ensures x * y <= float32_from_bits(0x40c00000)",
                "float32_product_upper",
            ),
            (
                "ensures x / y < float64_from_bits(0x4020000000000000u64)",
                "float64_quotient_upper",
            ),
            (
                "ensures x / y > float32_from_bits(0xc1000000)",
                "float32_quotient_lower",
            ),
            (
                "ensures x * float32_from_bits(0) >= float32_from_bits(0)",
                "float32_finite_between",
            ),
        ] {
            let expanded = check(&strict_products, claim).unwrap();
            assert!(expanded.contains(law), "{claim}: {expanded}");
        }

        let expanded = check(&strict_products, "ensures true").unwrap();
        for law in ["float64_product_lower", "float64_product_upper"] {
            assert!(expanded.contains(law), "{expanded}");
        }

        let finiteness = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float_finiteness_from_interval.md");
        for (claim, law) in [
            ("ensures isfinite(result)", "float64_finite_between"),
            (
                "ensures isfinite(x) by close();\n}\n\ntheorem strict_infinities(x:",
                "float32_finite_between",
            ),
            (
                "ensures isfinite(x) by close();\n}\n\ntheorem inclusive_bounds(x:",
                "float64_finite_between",
            ),
            (
                "ensures isfinite(x) by close();\n}\n\ntheorem finite_negated(x:",
                "float32_finite_between",
            ),
            ("ensures isfinite(-x)", "float64_finite_between"),
            ("ensures isfinite(x as double)", "float32_finite_between"),
            (
                "ensures x * float64_from_bits(0u64) >= float64_from_bits(0u64)",
                "float64_finite_between",
            ),
        ] {
            let expanded = check(&finiteness, claim).unwrap();
            assert!(expanded.contains(law), "{claim}: {expanded}");
        }

        let infinite_sum = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float_addition_at_infinite_bounds.md");
        for (claim, law) in [
            (
                "ensures result >= float64_from_bits(0x7ff0000000000000u64)",
                "float64_add_finite_monotone",
            ),
            (
                "ensures x + float32_from_bits(0x3f800000)",
                "float32_add_finite_monotone",
            ),
            (
                "ensures float32_from_bits(0x3f800000) + x",
                "float32_add_finite_monotone",
            ),
            (
                "ensures float64_from_bits(0xbff0000000000000u64) + x",
                "float64_add_finite_monotone",
            ),
            (
                "ensures x + float64_from_bits(0x3ff0000000000000u64)",
                "float64_add_finite_monotone",
            ),
        ] {
            let expanded = check(&infinite_sum, claim).unwrap();
            assert!(expanded.contains(law), "{claim}: {expanded}");
        }

        let infinite_difference = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/float_subtraction_at_infinite_bounds.md");
        for (claim, law) in [
            (
                "ensures result >= float64_from_bits(0x7ff0000000000000u64)",
                "float64_subtract_finite_monotone",
            ),
            (
                "ensures x - float32_from_bits(0x3f800000)",
                "float32_subtract_finite_monotone",
            ),
            (
                "ensures float32_from_bits(0x3f800000) - x",
                "float32_subtract_finite_monotone",
            ),
            (
                "ensures float64_from_bits(0xbff0000000000000u64) - x",
                "float64_subtract_finite_monotone",
            ),
            (
                "ensures x - float64_from_bits(0x3ff0000000000000u64)",
                "float64_subtract_finite_monotone",
            ),
        ] {
            let expanded = check(&infinite_difference, claim).unwrap();
            assert!(expanded.contains(law), "{claim}: {expanded}");
        }

        let infinity = directory.path().join("infinity.click");
        fs::write(
            &infinity,
            r#"theorem may_be_infinite(x: double) {
    requires x >= float64_from_bits(0xfff0000000000000u64);
    requires x < float64_from_bits(0x7ff0000000000000u64);
    ensures isfinite(x) by close();
}
theorem opposite_infinities(x: double) {
    requires x >= float64_from_bits(0x7ff0000000000000u64);
    ensures x + float64_from_bits(0xfff0000000000000u64)
        >= float64_from_bits(0x7ff0000000000000u64) by close();
}
theorem indeterminate_difference(x: double) {
    requires x >= float64_from_bits(0x7ff0000000000000u64);
    ensures x - float64_from_bits(0x7ff0000000000000u64)
        >= float64_from_bits(0x7ff0000000000000u64) by close();
}
theorem rejects_nan_subtrahend(a: float, b: float) {
    requires a <= b;
    ensures a - float32_from_bits(0x7fc00000)
        <= b - float32_from_bits(0x7fc00000) by {
        apply(click::float_order::float32_subtract_finite_monotone(
            float32_from_bits(0x7fc00000), a, b));
    }
}
theorem rounded_uint64_cast(x: uint64) {
    requires x <= 1024u64;
    ensures (x as float) <= float32_from_bits(0x44800000) by close();
}
theorem unchecked_cast_bound(x: uint64) {
    requires x <= 2048u64;
    ensures (x as float) <= float32_from_bits(0x44800000) by {
        apply(click::float_order::uint64_to_float32_le(x, 1024u64));
    }
}
"#,
        )
        .unwrap();
        let missing_bound = check(&infinity, "ensures isfinite(x)").unwrap_err();
        assert!(
            missing_bound.contains("unsuccessful search"),
            "{missing_bound}"
        );
        let opposite = check(
            &infinity,
            "ensures x + float64_from_bits(0xfff0000000000000u64)",
        )
        .unwrap_err();
        assert!(opposite.contains("unsuccessful search"), "{opposite}");
        let difference = check(
            &infinity,
            "ensures x - float64_from_bits(0x7ff0000000000000u64)",
        )
        .unwrap_err();
        assert!(difference.contains("unsuccessful search"), "{difference}");
        let nan = check(&infinity, "ensures a - float32_from_bits(0x7fc00000)").unwrap_err();
        assert!(
            nan.contains("unproved obligation: `isfinite(float32_from_bits(0x7fc00000))`"),
            "{nan}"
        );
        let rounded = check(
            &infinity,
            "ensures (x as float) <= float32_from_bits(0x44800000) by close();",
        )
        .unwrap();
        let (cast_proof, _) = rounded.split_once("theorem unchecked_cast_bound").unwrap();
        assert!(
            cast_proof.contains("float_order::uint64_to_float32_le"),
            "{rounded}"
        );
        let returning =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("mdtests/close_with_checked_bounds.md");
        let expanded = check(
            &returning,
            "ensures result <= float64_from_bits(0x4090000000000000u64)",
        )
        .unwrap();
        let (return_proof, _) = expanded.split_once("theorem rounded_upper").unwrap();
        assert!(
            return_proof.contains("float_order::uint64_to_float64_le"),
            "{expanded}"
        );
        let missing = check(
            &infinity,
            "ensures (x as float) <= float32_from_bits(0x44800000) by {",
        )
        .unwrap_err();
        assert!(missing.contains("unproved obligation"), "{missing}");

        let range = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/viewable_restrict_transport_expansion.md");
        let expanded = check(&range, "have viewable(p[a..b]) by {").unwrap();
        assert!(
            expanded.contains("separation::viewable_restrict"),
            "{expanded}"
        );
        let expanded = check(&range, "ensures viewable((p as (uint8 *))[0..4])").unwrap();
        // Both ranges cover the same bytes, so this is direct closure.
        assert!(
            expanded.contains("ensures viewable((p as (uint8 *))[0..4]) by {\n        close();"),
            "{expanded}"
        );

        let guard_spellings = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/normalize_using_reads_every_spelling_of_a_cited_premise.md");
        check(&guard_spellings, "ensures (if j > i { 1 } else { 2 }) == 1").unwrap();

        let nested_source = directory.path().join("nested.click");
        fs::write(
            &nested_source,
            r#"theorem nested(x: int32, y: int32) {
    requires x < y;
    requires y == 5;
    ensures (if x < y { if y == 5 { 8 } else { 3 } } else { 0 }) == 8 by {
        deduce(x < y, y == 5);
    }
}
"#,
        )
        .unwrap();
        let nested = check(&nested_source, "ensures").unwrap();
        assert!(nested.contains("rewrite("), "{nested}");
    }

    #[test]
    fn claim_expansion_proves_its_normalized_claims_in_goal_order() {
        let sequence = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let directory = env::temp_dir().join(format!(
            "click-expand-closers-{}-{sequence}",
            std::process::id()
        ));
        fs::create_dir(&directory).unwrap();
        let example = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/vector-push");
        let sidecar = fs::read_to_string(example.join("vector_push.click")).unwrap();
        // The contract without its proof, left to the implicit closer.
        let unproved = format!("{}}}\n", &sidecar[..sidecar.find("} by {").unwrap()]);
        fs::copy(
            example.join("vector_push.c"),
            directory.join("vector_push.c"),
        )
        .unwrap();
        let click_path = directory.join("vector_push.click");
        fs::write(&click_path, &unproved).unwrap();
        let selection = Selection::Claim(claim_location(
            &click_path,
            "ensures result == old(owner->len) + 1;",
        ));
        let expanded = run(&Arguments {
            click_path,
            selection,
            limits: RunLimits::expand(),
            output: None,
            in_place: false,
        })
        .expect("the contract should expand and recheck");
        let _ = fs::remove_dir_all(&directory);

        // These top-level facts establish the postconditions in declaration
        // order. The tactics used to close the resulting goals may vary.
        let proved_claims = expanded
            .lines()
            .filter_map(|line| line.strip_prefix("    have ")?.strip_suffix(" by {"))
            .collect::<Vec<_>>();
        assert_eq!(
            proved_claims,
            [
                "to_integer(result) == (to_integer(old(owner->len)) + 1)",
                "to_integer(owner->len) == (to_integer(old(owner->len)) + 1)",
                "owner->data[old(owner->len)] == value",
                "owner->cap == old(owner->cap)",
                "owner->data == old(owner->data)",
            ]
        );
    }

    #[test]
    fn parses_claim_selection_with_a_plain_path() {
        let arguments =
            parse_arguments(["--claim", "example.click:3:5", "example.click"].map(str::to_string))
                .expect("claim selection should parse");

        assert_eq!(arguments.click_path, PathBuf::from("example.click"));
        assert_eq!(
            arguments.selection,
            Selection::Claim("example.click:3:5".to_string())
        );
    }

    #[test]
    fn end_of_options_accepts_a_dash_prefixed_location() {
        let arguments = parse_arguments(["--", "-example.click:2:3"].map(str::to_string)).unwrap();
        assert_eq!(arguments.click_path, PathBuf::from("-example.click"));
    }

    #[test]
    fn run_expands_selected_unit_despite_unrelated_broken_proof() {
        let sequence = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let directory = env::temp_dir().join(format!(
            "click-expand-isolation-{}-{sequence}",
            std::process::id()
        ));
        fs::create_dir(&directory).unwrap();
        let good_c = "int32 good(int32 x) { return x; }";
        let bad_c = "int32 bad(int32 x) { return x; }";
        let click_source = r#"verifying "good.c";
verifying "bad.c";
int32 good(int32 x) {
    ensures result == x;
}
int32 bad(int32 x) {
    ensures result == x + 1 by close();
}
"#;
        let click_path = directory.join("project.click");
        fs::write(directory.join("good.c"), good_c).unwrap();
        fs::write(directory.join("bad.c"), bad_c).unwrap();
        fs::write(&click_path, click_source).unwrap();
        let sources = [("good.c", good_c), ("bad.c", bad_c)];
        let position = c_tactic_source_position(
            click_source,
            &sources,
            &claim(click_source, &sources, "ensures result == x;"),
            0,
        )
        .expect("selected tactic should have a source position");
        let arguments = Arguments {
            click_path,
            selection: Selection::Tactic {
                line: position.line,
                column: Some(position.column),
            },
            limits: RunLimits::expand(),
            output: None,
            in_place: false,
        };

        let expanded = run(&arguments)
            .expect("the command should ignore an unrelated broken proof during expansion");

        assert_ne!(expanded, click_source);
        assert!(
            expanded
                .ends_with("int32 bad(int32 x) {\n    ensures result == x + 1 by close();\n}\n")
        );
        fs::remove_dir_all(directory).unwrap();
    }

    /// A smart `have` nested in a proof `branch` arm is one site, selected by
    /// its `have` keyword or by the `close()` written in its body; both select
    /// the same checked expansion.
    #[test]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn a_smart_tactic_inside_a_nested_have_body_selects_the_have() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/guarded_postcondition_closes_after_call.md");
        let markdown = fs::read_to_string(&path).unwrap();
        let have_line = markdown
            .lines()
            .position(|line| line == "            have st.live == 1 by {")
            .expect("fixture should contain the nested smart have")
            + 1;
        let solve = markdown.lines().nth(have_line).unwrap();
        assert_eq!(solve.trim(), "deduce(", "{solve}");
        let run_at = |line: usize, column: usize| {
            run(&Arguments {
                click_path: path.clone(),
                selection: Selection::Tactic {
                    line,
                    column: Some(column),
                },
                limits: RunLimits::expand(),
                output: None,
                in_place: false,
            })
        };

        let from_solve = run_at(have_line + 1, solve.find("deduce").unwrap() + 1)
            .expect("the nested solve should select its smart have");
        let from_have = run_at(have_line, 13).expect("the have keyword should select it");

        assert_eq!(from_solve, from_have);
        // The selected have's `deduce` becomes an explicit closer.
        assert!(
            from_solve
                .lines()
                .zip(from_solve.lines().skip(1))
                .any(|(have, body)| have.trim() == "have st.live == 1 by {"
                    && body.trim() == "close();"),
            "{from_solve}"
        );
        // The written `deduce` is replaced, at whatever indentation.
        assert!(
            !from_solve
                .lines()
                .zip(from_solve.lines().skip(1))
                .any(|(solve, premise)| {
                    solve.trim() == "deduce("
                        && premise.trim()
                            == "to_integer(st.live) == to_integer(at(m, st.live) + got)"
                }),
            "{from_solve}"
        );
    }

    fn mdtest_path(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests")
            .join(name)
    }

    /// Runs one location selection end to end, including the ordinary
    /// verification of the rewritten source that `run` performs.
    fn run_location(path: &Path, location: &str) -> Result<String, String> {
        let arguments = parse_arguments([format!("{}:{location}", path.display())])?;
        run(&arguments)
    }

    fn markdown_line(path: &Path, line: usize) -> String {
        fs::read_to_string(path)
            .unwrap()
            .lines()
            .nth(line - 1)
            .unwrap()
            .to_string()
    }

    #[test]
    fn parses_a_location_without_a_column() {
        let arguments = parse_arguments(["volume:name/example.click:12".to_string()])
            .expect("a line-only location should parse");
        assert_eq!(
            arguments.click_path,
            PathBuf::from("volume:name/example.click")
        );
        assert_eq!(
            arguments.selection,
            Selection::Tactic {
                line: 12,
                column: None
            }
        );
        assert!(parse_arguments(["example.click".to_string()]).is_err());
        assert!(parse_arguments(["example.click:0".to_string()]).is_err());
    }

    /// Inside a proof `branch` arm: the line of the `close()` in a smart
    /// `have` body selects that `have`, as its keyword and any column
    /// inside it do; a line that starts no smart tactic selects nothing.
    #[test]
    #[ignore = "nightly: 0.9s in the parallel gate"]
    fn a_line_inside_a_branch_arm_selects_its_one_smart_tactic() {
        let path = mdtest_path("guarded_postcondition_closes_after_call.md");
        let markdown = fs::read_to_string(&path).unwrap();
        let have_line = markdown
            .lines()
            .position(|line| line == "            have st.live == 1 by {")
            .unwrap()
            + 1;
        let from_have = run_location(&path, &format!("{have_line}:13")).unwrap();
        assert_eq!(
            run_location(&path, &format!("{}", have_line + 1)).unwrap(),
            from_have
        );
        let premise_line = have_line + 2;
        assert!(
            markdown_line(&path, premise_line).contains(
                "to_integer(st.live) == to_integer(at(statement(1).entry, st.live) + got)"
            )
        );
        assert_eq!(
            run_location(&path, &format!("{premise_line}:24")).unwrap(),
            from_have
        );
        let error = run_location(&path, &format!("{premise_line}"))
            .expect_err("a premise line starts no smart tactic");
        assert!(
            error.contains(&format!(
                "{}:{premise_line}: no smart tactic starts on this line",
                path.display()
            )),
            "{error}"
        );
    }

    /// A tactic in a `cases` arm and one inside a nested smart `have` are
    /// addressed by line: expansion rewrites only the selected tactic's lines.
    #[test]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn lines_in_cases_arms_inside_a_have_body_select() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("cases.md");
        let original = fs::read_to_string(mdtest_path("proof_cases_after_c_branch_expands.md"))
            .unwrap()
            .replace(
                "result == 18 => {\n                close();",
                "result == 18 => {\n                deduce(result == 18);",
            )
            .replace(
                "have result < 0 by {\n                    close();",
                "have result < 0 by {\n                    deduce(result == -1);",
            );
        fs::write(&path, &original).unwrap();
        let original_lines = original.lines().collect::<Vec<_>>();
        let line_of = |text: &str| {
            original_lines
                .iter()
                .position(|line| line.trim() == text)
                .unwrap()
                + 1
        };
        let direct = line_of("result == 18 => {") + 1;
        let have = line_of("have result < 0 by {");
        assert_eq!(original_lines[direct - 1].trim(), "deduce(result == 18);");
        assert_eq!(original_lines[have].trim(), "deduce(result == -1);");
        assert_eq!(original_lines[have + 1].trim(), "}");
        // (selected line, first and last rewritten line): selecting the
        // closer in the nested `have` selects that whole `have`.
        for (line, first, last) in [(direct, direct, direct), (have + 1, have, have + 2)] {
            let expanded = run_location(&path, &line.to_string())
                .unwrap_or_else(|error| panic!("line {line}: {error}"));
            assert_ne!(expanded, original);
            let expanded_lines = expanded.lines().collect::<Vec<_>>();
            // Every other line of the proof is kept as written.
            assert_eq!(
                expanded_lines[..first - 1],
                original_lines[..first - 1],
                "line {line}:\n{expanded}"
            );
            let kept_after = original_lines.len() - last;
            assert_eq!(
                expanded_lines[expanded_lines.len() - kept_after..],
                original_lines[last..],
                "line {line}:\n{expanded}"
            );
        }
    }

    /// Loop phases: the smart `initialize by close()` of a frontier-local
    /// loop is selected by line.
    #[test]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn lines_in_loop_phases_select_their_smart_tactics() {
        let path = mdtest_path("c_decreases_count_up.md");
        let (line, text) = (27, "initialize by close();");
        assert_eq!(markdown_line(&path, line).trim(), text);
        let expanded = run_location(&path, &line.to_string())
            .unwrap_or_else(|error| panic!("line {line}: {error}"));
        assert!(!expanded.contains(text), "{expanded}");
    }

    /// Select the execution step in the threw arm by its source line.
    #[test]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn a_line_in_a_call_outcome_arm_selects_its_smart_tactic() {
        let path = mdtest_path("cpp_single_guard_throw_step.md");
        assert_eq!(
            markdown_line(&path, 84).trim(),
            "step_until(function.exit);"
        );
        let expanded = run_location(&path, "84").unwrap();
        let tail = expanded
            .split_once("        threw(error) => {\n")
            .expect("the threw arm is kept")
            .1;
        // The arm keeps its written `have`, and the selected `step_until`
        // becomes the explicit steps to the exit.
        let arm = tail
            .lines()
            .map(str::trim)
            .take_while(|line| !line.is_empty() && *line != "outcomes {")
            .collect::<Vec<_>>();
        assert_eq!(
            arm[..6],
            [
                "have error == 7 by close();",
                "step() by {",
                "close();",
                "}",
                "step();",
                "step();",
            ],
            "{expanded}"
        );
        assert!(
            !arm.iter()
                .take(8)
                .any(|line| line.starts_with("step_until(")),
            "{expanded}"
        );
    }

    /// Through the CLI on a sidecar: a smart tactic in a mixed `have` body
    /// is selected by its line, an ambiguous line lists its candidates as
    /// copy-pasteable locations, and a location between tactics is refused.
    #[test]
    fn line_selection_on_a_sidecar_lists_ambiguous_candidates() {
        let directory = env::temp_dir().join(format!(
            "click-expand-lines-{}-{}",
            std::process::id(),
            TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        fs::write(
            directory.join("identity.c"),
            "int32 identity(int32 x) { return x; }",
        )
        .unwrap();
        let click_path = directory.join("identity.click");
        let click_source = "verifying \"identity.c\";\n\
            int32 identity(int32 x) {\n\
            \x20   ensures result == x;\n\
            } by {\n\
            \x20   have x <= x by {\n\
            \x20       have x == x by { close(); }\n\
            \x20       deduce();\n\
            \x20   }\n\
            \x20   have x >= x by { have x == x by close(); deduce(); }\n\
            \x20   step_until(function.exit);\n\
            \x20   close();\n\
            }\n";
        fs::write(&click_path, click_source).unwrap();

        // Selection controls the rewritten span, not the closer's strategy.
        let assert_selected_closer_changed = |expanded: &str, offset: usize| {
            let suffix = &click_source[offset + "deduce();".len()..];
            assert!(expanded.starts_with(&click_source[..offset]), "{expanded}");
            assert!(expanded.ends_with(suffix), "{expanded}");
            let replacement = &expanded[offset..expanded.len() - suffix.len()];
            assert!(replacement.contains("close();"), "{expanded}");
            assert_ne!(expanded, click_source);
        };
        let expanded = run_location(&click_path, "7").unwrap();
        let selected = click_source.find("        deduce();\n").unwrap() + 8;
        assert_selected_closer_changed(&expanded, selected);
        let ambiguous = run_location(&click_path, "9").expect_err("line 9 is ambiguous");
        let path = click_path.display();
        assert!(
            ambiguous.contains(&format!(
                "{path}:9: 2 smart tactics start on this line; add the column of one of them:\n  {path}:9:37 `close` in `identity.click:4:3`\n  {path}:9:46 `deduce` in `identity.click:4:3`"
            )),
            "{ambiguous}"
        );
        let expanded = run_location(&click_path, "9:46").unwrap();
        let selected = click_source.rfind("deduce(); }").unwrap();
        assert_selected_closer_changed(&expanded, selected);
        let between =
            run_location(&click_path, "8:5").expect_err("a closing brace selects nothing");
        assert!(
            between.contains(&format!(
                "{path}:8:5: no smart tactic's source contains this location"
            )),
            "{between}"
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn run_expands_an_entire_claim_by_label() {
        let sequence = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let directory = env::temp_dir().join(format!(
            "click-expand-claim-{}-{sequence}",
            std::process::id()
        ));
        fs::create_dir(&directory).unwrap();
        let c_source = "int32 identity(int32 x) { return x; }";
        let click_source = r#"verifying "identity.c";
int32 identity(int32 x) {
    ensures result == x;
}
"#;
        let click_path = directory.join("project.click");
        fs::write(directory.join("identity.c"), c_source).unwrap();
        fs::write(&click_path, click_source).unwrap();
        let selection = Selection::Claim(claim_location(&click_path, "ensures"));
        let arguments = Arguments {
            click_path,
            selection,
            limits: RunLimits::expand(),
            output: None,
            in_place: false,
        };

        let expanded = run(&arguments).expect("the whole claim should expand and check");

        assert_ne!(expanded, click_source);
        assert!(!expanded.contains("step_until(function.exit);"));
        assert!(!expanded.contains("solve();"));
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn expands_memory_with_a_current_pointer_and_saved_index() {
        let click_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/borrowed_window_returns_what_was_lent.md");
        let selection = Selection::Claim(claim_location(
            &click_path,
            "have separate(memory(owner->data[owner->len]), memory(owner->data)) by { close(); }",
        ));
        run(&Arguments {
            click_path,
            selection,
            limits: RunLimits::expand(),
            output: None,
            in_place: false,
        })
        .expect("the generated preservation proof should parse and verify");
    }

    #[test]
    fn run_expands_a_pure_theorem_claim_by_label() {
        let directory = env::temp_dir().join(format!(
            "click-expand-pure-claim-{}-{}",
            std::process::id(),
            TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        let click_path = directory.join("project.click");
        let click_source = r#"theorem successor(x: int32) {
    ensures x == x by { close(); }
}
"#;
        fs::write(&click_path, click_source).unwrap();
        let selection = Selection::Claim(claim_location(&click_path, "ensures"));
        let arguments = Arguments {
            click_path,
            selection,
            limits: RunLimits::expand(),
            output: None,
            in_place: false,
        };

        let expanded = run(&arguments).expect("pure theorem claims should expand by label");

        assert_ne!(expanded, click_source);
        assert!(!expanded.contains("solve();"));
        let by_location = Selection::Claim(format!("{}:2:5", arguments.click_path.display()));
        let selection = expand_selection(
            None,
            click_source,
            &VerificationInput::Bundle(Vec::new()),
            &by_location,
            &SelectionReport {
                path: &arguments.click_path,
                line_offset: 0,
            },
        )
        .unwrap();
        assert_eq!(selection.claim, claim(click_source, &[], "ensures"));
        assert!(selection.whole_claim);
        fs::remove_dir_all(directory).unwrap();
    }

    /// A loop phase written in a `loop` tactic of a contract proof is
    /// selected by its label or by a line of its proof. Only the phase is
    /// rewritten, an omitted phase is written out, and each result is
    /// checked by verifying the contract proof that writes the phase.
    #[test]
    fn run_expands_a_loop_phase_by_label_and_by_line() {
        let directory = env::temp_dir().join(format!(
            "click-expand-loop-phase-{}-{}",
            std::process::id(),
            TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        let c_source = "int32 f(int32 a, int32 b) {
    while (a > 0) {
        a = 0;
        b = 0;
    }
    return a;
}
";
        let click_source = r#"verifying "phase.c";

int32 f(int32 a, int32 b) {
    requires a <= 0;
    ensures result <= 0;
} by {
    loop {
        decreases a + 1;
        invariant a <= 0;
        initialize by close();
    }
    step();
    close();
}
"#;
        let click_path = directory.join("project.click");
        fs::write(directory.join("phase.c"), c_source).unwrap();
        fs::write(&click_path, click_source).unwrap();
        let expand = |claim: String| {
            run(&Arguments {
                click_path: click_path.clone(),
                selection: Selection::Claim(claim),
                limits: RunLimits::expand(),
                output: None,
                in_place: false,
            })
        };

        let written = "initialize by close();";
        let start = click_source.find(written).unwrap();
        let end = start + written.len();
        let by_label = expand(claim_location(&click_path, written))
            .expect("the written phase should expand and check");
        assert!(by_label.starts_with(&click_source[..start]), "{by_label}");
        assert!(by_label.ends_with(&click_source[end..]), "{by_label}");
        let phase = &by_label[start..by_label.len() - (click_source.len() - end)];
        assert!(phase.starts_with("initialize by {"), "{phase}");
        assert!(!phase.contains("solve"), "{phase}");
        let line = click_source[..start].lines().count();
        let output = directory.join("project.expanded.click");
        entry_with([
            "--claim".to_string(),
            format!("{}:{line}", click_path.display()),
            "--output".to_string(),
            output.display().to_string(),
            click_path.display().to_string(),
        ])
        .expect("a loop phase selected by line can be written beside the input");
        assert_eq!(fs::read_to_string(output).unwrap(), by_label);

        let insertion = click_source.find("}\n    step();").unwrap();
        // The omitted phase is named at its `loop`.
        let omitted = expand(claim_location(&click_path, "loop {"))
            .expect("the omitted phase should expand and check");
        assert!(omitted.starts_with(&click_source[..insertion]), "{omitted}");
        assert!(omitted.ends_with(&click_source[insertion..]), "{omitted}");
        assert!(
            omitted[insertion..].starts_with("    maintain by {\n"),
            "{omitted}"
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn run_expands_and_rechecks_an_integer_theorem_application_by_label() {
        let directory = env::temp_dir().join(format!(
            "click-expand-integer-claim-{}-{}",
            std::process::id(),
            TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        let click_path = directory.join("project.click");
        let click_source = r#"theorem add_one(x: Integer) {
    requires x == x;
    ensures x + 1 > x by { close(); }
}

theorem use_add_one(x: Integer) {
    requires x == x;
    ensures x + 1 > x by { apply(add_one(x)); }
}
"#;
        fs::write(&click_path, click_source).unwrap();
        let selection = Selection::Claim(claim_location(
            &click_path,
            "ensures x + 1 > x by { apply(add_one(x)); }",
        ));
        let arguments = Arguments {
            click_path,
            selection,
            limits: RunLimits::expand(),
            output: None,
            in_place: false,
        };

        let expanded = run(&arguments)
            .expect("Integer theorem applications should expand and independently recheck");

        assert_ne!(expanded, click_source);
        // Bare application is itself a checked step with these premises.
        assert!(expanded.contains("apply(add_one(x));"));
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn invalid_generated_proof_replay_asks_for_a_bug_report() {
        let original = "theorem reflexive(x: Integer) { ensures x == x by close(); }";
        let inputs = VerificationInput::Bundle(Vec::new());
        let claim = &claim(original, &[], "ensures");
        verify_expansion(None, original, original, &inputs, claim, false).unwrap();

        for generated in [
            "theorem reflexive(x: Integer) { ensures x == x by { have x == x + 1 by close(); } }",
            "theorem reflexive(x: Integer) { ensures x == x by { ??? } }",
        ] {
            let error =
                verify_expansion(None, original, generated, &inputs, claim, false).unwrap_err();
            assert!(
                error.contains("report this as a bug") && error.contains(generated),
                "{error}"
            );
        }
    }

    #[test]
    fn close_replays_direct_hits_and_expands_its_search() {
        let source = r#"
theorem written(x: int32) {
    requires x == 0;
    ensures x == 0 by close();
}
theorem direct(x: int32) {
    requires x == 0;
    ensures x == 0 by close();
}
theorem fallback(x: int32) {
    ensures x == 0 implies x == 0 by close();
}
"#;
        let inputs = VerificationInput::Bundle(Vec::new());
        let direct = claim(
            source,
            &[],
            "ensures x == 0 by close();\n}\ntheorem fallback(x:",
        );
        verify_expansion(None, source, source, &inputs, &direct, true).unwrap();

        let claim = &claim(source, &[], "ensures x == 0 implies x == 0");
        verify_expansion(None, source, source, &inputs, claim, false).unwrap();
        assert!(verify_expansion(None, source, source, &inputs, claim, true).is_err());
        let expanded = generate_expansion(RunLimits::expand().work, || {
            click::surface::expand_c_claim_source_by_label(source, &[], claim)
                .map_err(|error| error.report())
        })
        .unwrap();
        assert!(expanded.contains("ensures x == 0 by close();"));
        let fallback = expanded.split("theorem fallback").nth(1).unwrap();
        assert!(fallback.contains("intro() {") && fallback.contains("close();"));
        assert!(!fallback.contains("known();") && !fallback.contains("solve();"));
        verify_expansion(None, source, &expanded, &inputs, claim, true).unwrap();
    }

    #[test]
    fn whole_claim_replay_refuses_search_even_in_nested_proofs() {
        let source = r#"
theorem neighbor(x: int32) {
    ensures x == 0 implies x == 0 by close();
}
theorem selected(x: int32) {
    ensures x == 0 implies x == 0 by {
        intro() {
            have x == 0 by { close(); }
            close();
        }
    }
}
"#;
        let inputs = VerificationInput::Bundle(Vec::new());
        let claim = &claim(source, &[], "ensures x == 0 implies x == 0 by {");
        verify_expansion(None, source, source, &inputs, claim, true).unwrap();
        for body in [
            "close();",
            "intro() { have forall (k: int32) { k == k } by { close(); } close(); }",
            "intro() {}",
        ] {
            let incomplete = source.replace(
                "intro() {\n            have x == 0 by { close(); }\n            close();\n        }",
                body,
            );
            assert_ne!(source, incomplete);
            verify_expansion(None, source, &incomplete, &inputs, claim, false).unwrap();
            let error =
                verify_expansion(None, source, &incomplete, &inputs, claim, true).unwrap_err();
            assert!(error.contains(claim), "{error}");
        }
    }

    #[test]
    fn generated_proof_check_stops_at_its_phase_work_budget() {
        let c_source = "int32 identity(int32 x) { return x; }";
        let click_source = r#"verifying "identity.c";
int32 identity(int32 x) {
    ensures result == x;
}
"#;
        let inputs =
            VerificationInput::Bundle(vec![("identity.c".to_string(), c_source.to_string())]);
        let check = || {
            verify_expansion(
                None,
                click_source,
                click_source,
                &inputs,
                &claim(click_source, &[("identity.c", c_source)], "ensures"),
                false,
            )
        };

        check().expect("the generated proof verifies within the default budgets");
        let bounded = || cli::within_phase_work_limit(CHECKING_PHASE, 10, check);
        let first = bounded().expect_err("ten units cannot check a generated proof");
        let second = bounded().expect_err("ten units cannot check a generated proof");
        assert!(
            first.starts_with("expansion stopped while checking the generated certificate:")
                && first.contains(
                    "the expansion check phase exhausted its deterministic work budget after 11 units (10 limit)"
                ),
            "{first}"
        );
        assert_eq!(first, second, "a work-budget verdict is deterministic");
        assert!(!first.contains("report this as a bug"), "{first}");
    }

    /// A directory holding the identity sidecar, its expansion's output
    /// path, and the location of its `ensures` tactic.
    fn identity_expansion_target() -> (PathBuf, PathBuf, PathBuf, String, &'static str) {
        let sequence = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let directory = env::temp_dir().join(format!(
            "click-expand-work-limit-{}-{sequence}",
            std::process::id()
        ));
        fs::create_dir(&directory).unwrap();
        let c_source = "int32 identity(int32 x) { return x; }";
        let click_source = r#"verifying "identity.c";
int32 identity(int32 x) {
    ensures result == x;
}
"#;
        let click_path = directory.join("project.click");
        let output_path = directory.join("expanded.click");
        fs::write(directory.join("identity.c"), c_source).unwrap();
        fs::write(&click_path, click_source).unwrap();
        let position = c_tactic_source_position(
            click_source,
            &[("identity.c", c_source)],
            &claim(click_source, &[("identity.c", c_source)], "ensures"),
            0,
        )
        .unwrap();
        let location = format!(
            "{}:{}:{}",
            click_path.display(),
            position.line,
            position.column
        );
        (directory, click_path, output_path, location, click_source)
    }

    fn expand_identity(work_limit: usize, output: &Path, location: &str) -> Result<(), String> {
        entry_with([
            "--work-limit".to_string(),
            work_limit.to_string(),
            "--output".to_string(),
            output.display().to_string(),
            location.to_string(),
        ])
    }

    #[test]
    fn an_exhausted_phase_work_budget_writes_no_artifact() {
        let (directory, click_path, output_path, location, click_source) =
            identity_expansion_target();

        let error = expand_identity(20, &output_path, &location)
            .expect_err("an exhausted work budget must fail before output");

        assert!(
            error.starts_with("work limit reached:")
                && error.contains(
                    "the expansion generation phase exhausted its deterministic work budget"
                )
                && error.contains("(20 limit)")
                && !error.contains("crash-containment"),
            "{error}"
        );
        assert!(
            !output_path.exists(),
            "a failed expansion wrote an artifact"
        );
        assert_eq!(fs::read_to_string(&click_path).unwrap(), click_source);
        fs::remove_dir_all(directory).unwrap();
    }

    /// Generation and checking each get `--work-limit`: an expansion whose
    /// two phases together spend more than the limit, while each spends less,
    /// is written.
    #[test]
    fn generation_and_checking_each_have_their_own_work_budget() {
        let (directory, _, output_path, location, _) = identity_expansion_target();
        let total = click::instrumentation::with_phase_work_limit("measure", usize::MAX, || {
            expand_identity(cli::DEFAULT_EXPANSION_WORK_LIMIT, &output_path, &location)
                .expect("the identity expansion fits the default budgets");
            click::instrumentation::run_work_used().unwrap()
        });
        fs::remove_file(&output_path).unwrap();

        expand_identity(total - 1, &output_path, &location)
            .expect("neither phase alone spends the two phases' total");

        assert!(output_path.exists());
        fs::remove_dir_all(directory).unwrap();
    }
}

#[cfg(test)]
mod output_context_tests {
    use super::tests::claim_location;
    use super::*;
    use click::cli::read_verification_inputs;
    use click::surface::verify_c_sources;
    use std::env;

    fn setup_source_bundle(sequence: u64) -> (PathBuf, PathBuf, PathBuf) {
        let directory = env::temp_dir().join(format!(
            "click-expand-context-{}-{sequence}",
            std::process::id()
        ));
        if directory.exists() {
            fs::remove_dir_all(&directory).unwrap();
        }
        fs::create_dir_all(directory.join("source")).unwrap();
        fs::create_dir_all(directory.join("out")).unwrap();
        let c_source = "int32 identity(int32 x) { return x; }";
        let click_source = r#"verifying "identity.c";
int32 identity(int32 x) {
    ensures result == x;
}
"#;
        fs::write(directory.join("source/identity.c"), c_source).unwrap();
        let click_path = directory.join("source/identity.click");
        fs::write(&click_path, click_source).unwrap();
        let source_c = directory.join("source/identity.c");
        (directory, click_path, source_c)
    }

    fn assert_emitted_verifies(output: &Path) {
        let emitted = fs::read_to_string(output).expect("the expansion artifact exists");
        let inputs = read_verification_inputs(output, &emitted)
            .expect("the emitted artifact must load its inputs at the output path");
        let sources = match inputs {
            VerificationInput::Bundle(sources) => sources,
            _ => panic!("a source-bundle expansion must select a source bundle"),
        };
        verify_c_sources(&emitted, &[(&sources[0].0, sources[0].1.as_str())])
            .expect("the emitted artifact must verify through the output-path loading rules");
    }

    #[test]
    fn output_in_another_directory_is_rejected_before_writing() {
        let (directory, click_path, _) =
            setup_source_bundle(TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed));
        let output = directory.join("out/identity.click");

        let error = entry_with([
            "--claim".to_string(),
            claim_location(&click_path, "ensures"),
            "--output".to_string(),
            output.display().to_string(),
            click_path.display().to_string(),
        ])
        .expect_err("output must stay beside the input");

        assert!(
            error.contains("must be in the input's directory"),
            "{error}"
        );
        assert_eq!(fs::read_dir(directory.join("out")).unwrap().count(), 0);
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn markdown_output_in_another_directory_is_rejected() {
        let input = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/termination_ordinary_proof_steps.md");
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("expanded.md");
        let error = entry_with([
            "--claim".to_string(),
            "program.termination".to_string(),
            "--output".to_string(),
            output.display().to_string(),
            input.display().to_string(),
        ])
        .expect_err("Markdown output must stay beside the input");

        assert!(
            error.contains("must be in the input's directory"),
            "{error}"
        );
        assert!(!output.exists());
    }

    #[test]
    fn output_in_the_same_directory_preserves_declared_sources() {
        let (directory, click_path, _) =
            setup_source_bundle(TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed));
        let output = directory.join("source/../source/expanded.click");

        entry_with([
            "--claim".to_string(),
            claim_location(&click_path, "ensures"),
            "--output".to_string(),
            output.display().to_string(),
            click_path.display().to_string(),
        ])
        .expect("equivalent paths name the same source directory");

        let emitted = fs::read_to_string(&output).unwrap();
        assert!(
            emitted.starts_with("verifying \"identity.c\";\n"),
            "{emitted}"
        );
        assert_emitted_verifies(&output);
        fs::remove_dir_all(directory).unwrap();
    }
}

// Prepared-import behavior mirrors `tests/compiler_import.rs`, which only
// runs where GNU GCC exists.
#[cfg(all(test, not(target_os = "macos")))]
mod prepared_output_tests {
    use super::*;
    use click::cli::read_verification_inputs;
    use std::env;

    fn setup_prepared(sequence: u64) -> PathBuf {
        // The import loader rejects symlinked root components, so the
        // fixture runs from the canonical temporary tree.
        let directory = fs::canonicalize(env::temp_dir())
            .unwrap_or_else(|_| env::temp_dir())
            .join(format!(
                "click-expand-prepared-{}-{sequence}",
                std::process::id()
            ));
        if directory.exists() {
            fs::remove_dir_all(&directory).unwrap();
        }
        fs::create_dir_all(&directory).unwrap();
        fs::create_dir_all(directory.join("configured")).unwrap();
        for (path, contents) in [
            (
                "main.c",
                include_str!("../../tests/fixtures/compiler-import/main.c"),
            ),
            (
                "context.h",
                include_str!("../../tests/fixtures/compiler-import/context.h"),
            ),
            (
                "main.click",
                include_str!("../../tests/fixtures/compiler-import/main.click"),
            ),
            (
                "configured/configured.h",
                include_str!("../../tests/fixtures/compiler-import/configured/configured.h"),
            ),
        ] {
            fs::write(directory.join(path), contents).unwrap();
        }
        assert!(
            Path::new("/usr/bin/gcc").is_file(),
            "prepared-import fixture requires GCC at /usr/bin/gcc; provision it before scripts/check.sh"
        );
        let project = serde_json::json!({
            "target": "x86_64-unknown-linux-gnu",
                "mode": "kernel",
            "units": {"main": {
                "language": "c",
                "compiler": "/usr/bin/gcc",
                "env": {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "SOURCE_DATE_EPOCH": "0"},
                "args": ["-DVARIANT=1", "-isystem", "configured"],
                "sources": {"main.c": {}}
            }}
        });
        let project_file = directory.join(click::project::FILE_NAME);
        fs::write(&project_file, serde_json::to_vec_pretty(&project).unwrap()).unwrap();
        click::project::Project::load(&project_file)
            .and_then(|project| project.lock())
            .expect("lock the prepared import");
        directory
    }

    #[test]
    #[ignore = "nightly: 3s in the parallel gate"]
    fn a_prepared_import_sidecar_refuses_a_renamed_output() {
        let directory = setup_prepared(TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed));
        let renamed = directory.join("renamed.click");
        let rename_error = entry_with([
            "--claim".to_string(),
            "ensures result == 15;\n}\n\nint32".to_string(),
            "--output".to_string(),
            renamed.display().to_string(),
            directory.join("main.click").display().to_string(),
        ])
        .expect_err("prepared sidecars use in-place expansion");
        assert!(rename_error.contains("prepared import"), "{rename_error}");
        assert!(
            !renamed.exists(),
            "a rejected rename must not write the artifact"
        );
        fs::remove_dir_all(directory).unwrap();
    }
    /// Confirms the fixture drives the exact prepared-input path the reject
    /// protects: loading the manifest yields one prepared C import.
    #[test]
    #[ignore = "nightly: 3s in the parallel gate"]
    fn the_prepared_fixture_selects_the_prepared_input_route() {
        let directory = setup_prepared(TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed));
        let click_path = directory.join("main.click");
        let inputs =
            read_verification_inputs(&click_path, &fs::read_to_string(&click_path).unwrap())
                .expect("a locked manifest must select the prepared route");
        assert!(inputs.is_prepared(), "the fixture must be prepared");
        fs::remove_dir_all(directory).unwrap();
    }
}
