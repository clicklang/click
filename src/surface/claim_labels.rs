//! The names Click prints for proof obligations and accepts back from
//! `click expand --claim`, `click audit --claim`, and diagnostics.
//!
//! A claim is named by where it is written: the keyword of the clause that
//! states it (`ensures`, `owns`, `produces`, `exceptional`), the `by` of a
//! grouped proof, or a function's name for the body-safety claim of a
//! contract that states none. The name prints as `file:line:column`.
//!
//! The name is a display and lookup name only. The kernel identifies a
//! claim by its position among the owner's flattened claims
//! ([`crate::kernel::FunctionContractClaimKey`]); a flattened aggregate
//! clause gives several kernel claims the one name of the clause the author
//! wrote.

/// The identity of one proof obligation: what diagnostics print for it and
/// what `click expand --claim` and `click audit --claim` select. It also
/// records the declaration (function, theorem, or tactic) that owns the
/// claim, so a reader asks for the owner instead of taking the printed
/// identity apart. Equality, order, and hashing use the identity alone.
#[derive(Clone, Debug)]
pub struct ClaimId {
    owner: std::sync::Arc<str>,
    text: std::sync::Arc<str>,
    /// The identity followed by the owner, as messages print the claim.
    printed: std::sync::Arc<str>,
}

impl ClaimId {
    /// The claim of `owner` written at `position`. A declaration built
    /// without a source has no position, and its claims are named by their
    /// owner alone.
    pub(crate) fn at(owner: &str, position: Option<&crate::source::SourcePosition>) -> Self {
        Self::at_named(owner, None, position)
    }

    /// As [`Self::at`], for a clause the author named, `ensures name: P`:
    /// messages print the name beside the owner, `12:5 (name in f)`. The
    /// name is not part of the identity.
    pub(crate) fn at_named(
        owner: &str,
        name: Option<&str>,
        position: Option<&crate::source::SourcePosition>,
    ) -> Self {
        let text = match position {
            Some(position) => match &position.origin {
                Some(origin) => format!("{}:{}:{}", origin.filename, origin.line, position.column),
                None => format!("{}:{}", position.line, position.column),
            },
            None => owner.to_string(),
        };
        Self::with_name(owner, name, text)
    }

    pub(crate) fn new(owner: &str, text: String) -> Self {
        Self::with_name(owner, None, text)
    }

    fn with_name(owner: &str, name: Option<&str>, text: String) -> Self {
        let printed = if text == "program.termination" || text == owner {
            text.clone()
        } else {
            let display = crate::languages::source_display_name(owner);
            let owner = display.as_deref().unwrap_or(owner);
            match name {
                Some(name) => format!("{text} ({name} in {owner})"),
                None => format!("{text} (in {owner})"),
            }
        };
        Self {
            owner: owner.into(),
            text: text.into(),
            printed: printed.into(),
        }
    }

    /// The claim as messages print it: its identity followed by the
    /// declaration that owns it, `file.click:12:5 (in f)`.
    pub fn printed(&self) -> &str {
        &self.printed
    }

    /// The whole-program termination claim, which no declaration owns.
    pub fn program_termination() -> &'static Self {
        static CLAIM: std::sync::OnceLock<ClaimId> = std::sync::OnceLock::new();
        CLAIM.get_or_init(|| Self::new("program", "program.termination".to_string()))
    }

    /// A claim for a unit test that builds a proof without a declaration:
    /// `name` is its printed identity and the part before its first `.` its
    /// owner. Leaked, so a test proof can borrow it for any lifetime.
    #[cfg(test)]
    pub(crate) fn test(name: &str) -> &'static Self {
        let owner = name.split_once('.').map_or(name, |(owner, _)| owner);
        Box::leak(Box::new(Self::new(owner, name.to_string())))
    }

    /// Whether this is [`Self::program_termination`].
    pub fn is_program_termination(&self) -> bool {
        &*self.text == "program.termination"
    }

    /// The declaration that owns this claim.
    pub fn owner(&self) -> &str {
        &self.owner
    }

    /// The printed identity.
    pub fn as_str(&self) -> &str {
        &self.text
    }
}

impl PartialEq for ClaimId {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl Eq for ClaimId {}

impl PartialEq<&str> for ClaimId {
    fn eq(&self, other: &&str) -> bool {
        &*self.text == *other
    }
}

#[cfg(test)]
impl PartialEq<String> for ClaimId {
    fn eq(&self, other: &String) -> bool {
        *self.text == **other
    }
}

/// Builds a test claim as [`ClaimId::test`] does.
#[cfg(test)]
impl From<&str> for ClaimId {
    fn from(name: &str) -> Self {
        Self::test(name).clone()
    }
}

impl std::hash::Hash for ClaimId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.text.hash(state);
    }
}

impl PartialOrd for ClaimId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ClaimId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.text.cmp(&other.text)
    }
}

/// A claim prints as its identity followed by the declaration that owns
/// it, `file.click:12:5 (in f)`, so a message says both where the claim is
/// written and whose it is. `click expand --claim` and `click audit --claim`
/// accept the printed form.
impl std::fmt::Display for ClaimId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.printed)
    }
}

/// `argument` without the ` (in owner)` or ` (name in owner)` a printed
/// claim ends with.
pub fn strip_printed_owner(argument: &str) -> &str {
    argument
        .strip_suffix(')')
        .and_then(|rest| rest.split_once(" ("))
        .filter(|(_, note)| note.starts_with("in ") || note.contains(" in "))
        .map_or(argument, |(identity, _)| identity)
}

/// The kind of written claim clause.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum ClaimClauseKind {
    /// `ensures P`.
    Ensures,
    /// `owns R`: the function returns the resource it was lent.
    Owns,
    /// `produces R`, including one nested in a contract `if`.
    Produces,
}

/// The claim `text` points at in `source`, read with the C sources
/// `c_sources`: the innermost claim whose clause or proof covers the first
/// character of `text` (or the character after a `‸` in it), as
/// `click expand --claim FILE:LINE:COLUMN` selects it. `text` must occur
/// exactly once.
#[cfg(test)]
#[track_caller]
pub(crate) fn claim(source: &str, c_sources: &[(&str, &str)], text: &str) -> String {
    claim_with_inputs(
        source,
        &super::ProgramInputs::Bundle(c_sources.to_vec()),
        text,
    )
}

#[cfg(test)]
#[track_caller]
pub(crate) fn expand_claim(source: &str, c_sources: &[(&str, &str)], text: &str) -> String {
    let label = claim(source, c_sources, text);
    super::expand_c_claim_source_by_label(source, c_sources, &label).unwrap()
}

/// As [`claim`], for `source` verified against `inputs`.
#[cfg(test)]
#[track_caller]
pub(crate) fn claim_with_inputs(
    source: &str,
    inputs: &super::ProgramInputs<'_>,
    text: &str,
) -> String {
    super::expansion::claim_by_text(None, source, inputs, text)
}

/// `claim`, named in `source`, as the expansion `expanded` places it. A
/// written proof moves every claim after its insertion point, so a test
/// checks expanded text under this name, never under `claim` itself.
#[cfg(test)]
#[track_caller]
pub(crate) fn claim_after_expansion(
    source: &str,
    expanded: &str,
    c_sources: &[(&str, &str)],
    claim: &str,
) -> String {
    super::claim_in_rewritten_source(
        None,
        source,
        expanded,
        &super::ProgramInputs::Bundle(c_sources.to_vec()),
        claim,
    )
    .unwrap_or_else(|error| panic!("{claim}: {}", error.report()))
    .as_str()
    .to_string()
}

/// Recheck the entire expanded source with implicit solving disabled for the rewritten claim.
#[cfg(test)]
#[track_caller]
pub(crate) fn replay_expanded_claim(
    source: &str,
    expanded: &str,
    c_sources: &[(&str, &str)],
    selected_claim: &str,
) -> Result<Vec<super::VerifiedProgramTheorem>, String> {
    let claim = claim_after_expansion(source, expanded, c_sources, selected_claim);
    super::without_implicit_solve_for_claim(&claim, || {
        super::verify_c_sources(expanded, c_sources).map_err(|error| error.report())
    })
}

/// As [`claim`], in `project`'s entry module.
#[cfg(test)]
#[track_caller]
pub(crate) fn claim_in_project(
    project: &super::ClickProject,
    inputs: &super::ProgramInputs<'_>,
    text: &str,
) -> String {
    super::expansion::claim_by_text(Some(project), "", inputs, text)
}

/// As [`claim`], for a sidecar of a prepared program.
#[cfg(test)]
#[track_caller]
pub(crate) fn claim_prepared(
    source: &str,
    import: impl Into<crate::languages::PreparedProgram>,
    text: &str,
) -> String {
    claim_with_inputs(source, &super::ProgramInputs::program(import), text)
}

#[cfg(test)]
mod rewritten_source_tests {
    use crate::surface::{ProgramInputs, claim_in_rewritten_source};

    /// Writing out an implicit grouped proof moves the contract claim from
    /// the closing brace to the new `by`, and a line added above moves every
    /// claim; the rewritten source still names the same claim.
    #[test]
    fn a_rewrite_that_moves_a_claim_keeps_naming_it() {
        let sources = [("id.c", "int32 id(int32 x) { return x; }")];
        let inputs = ProgramInputs::Bundle(sources.to_vec());
        let original = "verifying \"id.c\";\nint32 id(int32 x) {\n    ensures result == x;\n}\n";
        let rewritten = "verifying \"id.c\";\n\nint32 id(int32 x) {\n    ensures result == x;\n} by {\n    step();\n    close();\n}\n";
        let before = super::claim(original, &sources, "ensures result");
        let after = super::claim(rewritten, &sources, "ensures result");
        assert_ne!(before, after);
        let translated =
            claim_in_rewritten_source(None, original, rewritten, &inputs, &before).unwrap();
        assert_eq!(translated.as_str(), after);
        // Without a rewrite the claim is unchanged.
        let same = claim_in_rewritten_source(None, original, original, &inputs, &before).unwrap();
        assert_eq!(same.as_str(), before);
    }
}
