//! Claims named by unique source text, selected as
//! `click expand --claim FILE:LINE:COLUMN` selects them: the innermost claim
//! whose clause or proof covers the first character of the text, or the
//! character after a `‸` in it when the unique text must start earlier.

#![allow(dead_code)]

use std::path::Path;

use click::surface::{ClaimLocationScope, ClickProject, ProgramInputs, claim_at};

/// The line and column `text` points at in `source`. `text` without its
/// `‸` must occur exactly once.
#[track_caller]
pub fn position(source: &str, text: &str) -> (usize, usize) {
    let (needle, point) = match text.split_once('‸') {
        Some((before, after)) => (format!("{before}{after}"), before.len()),
        None => (text.to_string(), 0),
    };
    let mut found = source.match_indices(&needle);
    let (offset, _) = found
        .next()
        .unwrap_or_else(|| panic!("`{needle}` does not occur in the Click source"));
    assert!(
        found.next().is_none(),
        "`{needle}` occurs more than once in the Click source; point at unique text"
    );
    let offset = offset + point;
    let prefix = &source[..offset];
    let line = prefix.matches('\n').count() + 1;
    let line_start = prefix.rfind('\n').map_or(0, |newline| newline + 1);
    (line, source[line_start..offset].chars().count() + 1)
}

/// The `PATH:LINE:COLUMN` argument that names the claim `text` points at in
/// the Click file `path`.
#[track_caller]
pub fn location(path: &Path, text: &str) -> String {
    let source = std::fs::read_to_string(path)
        .unwrap_or_else(|error| panic!("reading {}: {error}", path.display()));
    let (line, column) = position(&source, text);
    format!("{}:{line}:{column}", path.display())
}

/// The claim `text` points at in `source`, verified against `inputs`.
#[track_caller]
pub fn claim(source: &str, inputs: &ProgramInputs<'_>, text: &str) -> String {
    let (line, column) = position(source, text);
    claim_at(
        None,
        source,
        inputs,
        line,
        Some(column),
        ClaimLocationScope::Innermost,
    )
    .unwrap_or_else(|error| panic!("`{text}`: {}", error.reason))
    .label
    .as_str()
    .to_string()
}

/// As [`claim`], in `project`'s entry module.
#[track_caller]
pub fn claim_in_project(project: &ClickProject, inputs: &ProgramInputs<'_>, text: &str) -> String {
    let source = project.entry_source().expect("the project's entry module");
    let (line, column) = position(source, text);
    claim_at(
        Some(project),
        source,
        inputs,
        line,
        Some(column),
        ClaimLocationScope::Innermost,
    )
    .unwrap_or_else(|error| panic!("`{text}`: {}", error.reason))
    .label
    .as_str()
    .to_string()
}

/// As [`claim`], for a sidecar of a prepared program.
#[track_caller]
pub fn claim_prepared(
    source: &str,
    import: impl Into<click::languages::PreparedProgram>,
    text: &str,
) -> String {
    claim(source, &ProgramInputs::program(import), text)
}

/// The claim `text` points at in a sidecar of a prepared program, as a
/// failure message prints it: `` `ID (in `` followed by its owner.
#[track_caller]
pub fn named_in_failure(
    source: &str,
    import: impl Into<click::languages::PreparedProgram>,
    text: &str,
) -> String {
    format!("`{} (in ", claim_prepared(source, import, text))
}

/// The declaration that owns the claim `site` belongs to, in `project`'s
/// entry module: a claim is named by its source position, not its owner.
#[track_caller]
pub fn site_owner(
    project: &ClickProject,
    inputs: &ProgramInputs<'_>,
    site: &click::surface::SmartTacticSourceSite,
) -> String {
    let source = project.entry_source().expect("the project's entry module");
    claim_at(
        Some(project),
        source,
        inputs,
        site.position.line,
        Some(site.position.column),
        ClaimLocationScope::Innermost,
    )
    .unwrap_or_else(|error| panic!("{}: {}", site.claim_label, error.reason))
    .owner
}
