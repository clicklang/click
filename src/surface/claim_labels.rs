//! The labels Click prints for proof obligations and accepts back from
//! `click expand --claim`, `click audit --claim`, and diagnostics.
//!
//! A claim is named by its owner (a function, theorem, or tactic) and either
//! the name the author wrote (`ensures sorted: P` is `f.sorted`) or the kind
//! of clause it was written as and its 0-based position among the owner's
//! clauses of that kind: the third written `ensures` is `f.ensures_2`
//! however many `owns` or `produces` clauses come before it. A grouped proof
//! is `f.contract`.
//!
//! The label is a display and lookup name only. The kernel identifies a
//! claim by its position among the owner's flattened claims
//! ([`crate::kernel::FunctionContractClaimKey`]); a flattened aggregate
//! clause gives several kernel claims the one label of the clause the author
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
}

impl ClaimId {
    pub(crate) fn new(owner: &str, text: String) -> Self {
        Self {
            owner: owner.into(),
            text: text.into(),
        }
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

/// A claim reads as its printed identity wherever text is wanted: in
/// messages, timings, and other output.
impl std::ops::Deref for ClaimId {
    type Target = str;

    fn deref(&self) -> &str {
        &self.text
    }
}

impl std::fmt::Display for ClaimId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text)
    }
}

/// The kind of written clause a claim comes from; its word names the claim.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum ClaimClauseKind {
    /// `ensures P`.
    Ensures,
    /// `exceptional ensures P`.
    ExceptionalEnsures,
    /// `owns R`: the function returns the resource it was lent.
    Owns,
    /// `produces R`, including one nested in a contract `if`.
    Produces,
}

impl ClaimClauseKind {
    const ALL: [Self; 4] = [
        Self::Ensures,
        Self::ExceptionalEnsures,
        Self::Owns,
        Self::Produces,
    ];

    /// The word a label spells the kind with.
    pub(crate) const fn word(self) -> &'static str {
        match self {
            Self::Ensures => "ensures",
            Self::ExceptionalEnsures => "exceptional_ensures",
            Self::Owns => "owns",
            Self::Produces => "produces",
        }
    }

    /// The kind of a postcondition clause, read from the clause itself. The
    /// parser records the kind as written; this serves blocks built without
    /// a source and agrees with the parser for every clause it builds.
    pub(crate) fn of_ensure(clause: &super::EnsureClause) -> Self {
        match clause.ensure() {
            super::Ensure::Resource(_) if clause.borrowed() => Self::Owns,
            super::Ensure::Resource(_) => Self::Produces,
            super::Ensure::Proposition(_) => Self::Ensures,
        }
    }
}

/// One written claim clause: its kind and its 0-based position among its
/// owner's clauses of that kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct ClaimClauseId {
    pub(crate) kind: ClaimClauseKind,
    pub(crate) index: usize,
}

/// Numbers written clauses per kind, in source order.
#[derive(Clone, Debug, Default)]
pub(crate) struct ClaimClauseCounter {
    counts: [usize; ClaimClauseKind::ALL.len()],
}

impl ClaimClauseCounter {
    /// The id of the next written clause of `kind`.
    pub(crate) fn next(&mut self, kind: ClaimClauseKind) -> ClaimClauseId {
        let count = &mut self.counts[kind as usize];
        let id = ClaimClauseId {
            kind,
            index: *count,
        };
        *count += 1;
        id
    }
}

/// The label of a claim of `owner`: its written name, or its clause kind
/// and per-kind index.
pub(crate) fn claim_label(owner: &str, name: Option<&str>, id: ClaimClauseId) -> ClaimId {
    ClaimId::new(
        owner,
        match name {
            Some(name) => format!("{owner}.{name}"),
            None => format!("{owner}.{}_{}", id.kind.word(), id.index),
        },
    )
}

/// The label of `owner`'s grouped proof, or of a tactic's whole contract.
pub(crate) fn contract_claim_label(owner: &str) -> ClaimId {
    ClaimId::new(owner, format!("{owner}.contract"))
}

/// The label of a function's body-safety obligation, proved when the
/// contract states no claim.
pub(crate) fn body_safety_label(owner: &str) -> ClaimId {
    ClaimId::new(owner, format!("{owner}.body_safety"))
}

/// The label of a loop phase proof: `f.loop(0).initialize` or
/// `f.loop(0).maintain`.
pub(crate) fn loop_phase_claim_label(owner: &str, loop_index: usize, phase: &str) -> ClaimId {
    ClaimId::new(owner, format!("{owner}.loop({loop_index}).{phase}"))
}

/// The loop index and phase a loop phase label of `owner` names, by
/// [`loop_phase_claim_label`].
pub(crate) fn parse_loop_phase_claim_label<'a>(
    owner: &str,
    label: &'a str,
) -> Option<(usize, &'a str)> {
    let rest = label.strip_prefix(owner)?.strip_prefix(".loop(")?;
    let (loop_index, phase) = rest.split_once(").")?;
    matches!(phase, "initialize" | "maintain" | "otherwise")
        .then_some(())
        .and(loop_index.parse().ok())
        .map(|loop_index| (loop_index, phase))
}

/// The ids of written clauses flattened into claims: `source_clauses[i]` is
/// the written clause claim `i` came from and `kinds[c]` the kind of written
/// clause `c`. Members of one flattened clause share its id.
pub(crate) fn flattened_claim_ids(
    kinds: &[ClaimClauseKind],
    source_clauses: &[usize],
) -> Vec<ClaimClauseId> {
    let mut counter = ClaimClauseCounter::default();
    let written = kinds
        .iter()
        .map(|kind| counter.next(*kind))
        .collect::<Vec<_>>();
    source_clauses
        .iter()
        .map(|source| written[*source])
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_clause_kind_counts_separately() {
        use ClaimClauseKind::*;
        let ids = flattened_claim_ids(
            &[Owns, Ensures, Produces, Owns, Ensures],
            &[0, 1, 2, 2, 3, 4],
        );
        let labels = ids
            .iter()
            .map(|id| claim_label("f", None, *id).to_string())
            .collect::<Vec<_>>();
        assert_eq!(
            labels,
            [
                "f.owns_0",
                "f.ensures_0",
                "f.produces_0",
                "f.produces_0",
                "f.owns_1",
                "f.ensures_1"
            ]
        );
        assert_eq!(
            claim_label(
                "f",
                Some("sorted"),
                ClaimClauseId {
                    kind: Ensures,
                    index: 3
                }
            )
            .as_str(),
            "f.sorted"
        );
        assert_eq!(
            claim_label(
                "f",
                None,
                ClaimClauseId {
                    kind: ExceptionalEnsures,
                    index: 1
                }
            )
            .as_str(),
            "f.exceptional_ensures_1"
        );
        assert_eq!(contract_claim_label("f").as_str(), "f.contract");
        assert_eq!(
            loop_phase_claim_label("f", 2, "maintain").as_str(),
            "f.loop(2).maintain"
        );
        assert_eq!(
            parse_loop_phase_claim_label("f", "f.loop(2).maintain"),
            Some((2, "maintain"))
        );
        assert_eq!(
            parse_loop_phase_claim_label("f", "f.loop(2).preserve"),
            None
        );
        assert_eq!(parse_loop_phase_claim_label("f", "f.loop(2).other"), None);
        assert_eq!(
            parse_loop_phase_claim_label("g", "f.loop(2).maintain"),
            None
        );
    }
}
