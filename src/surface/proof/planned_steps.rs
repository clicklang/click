//! Steps that proof search planned.
//!
//! A smart tactic's search builds explicit proof steps and has the ordinary
//! checker accept each one. Such a step is Click's construction, not the
//! proof author's: when the checker refuses one and that refusal leaves the
//! search, Click failed, so it is reported as an internal error that names
//! the planned step rather than as a tactic error in the written proof.
//! A refused candidate the search discards, a search miss, a work-budget
//! stop, and a step the author wrote are unaffected.

use crate::surface::proof_certificate::{ProofCertificate, ProofStep};
use crate::surface::{ClickError, ClickErrorKind, ProofRefusal};

thread_local! {
    static SEARCH_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Runs a proof search. Every step checked inside it is a planned step.
pub(super) fn within_search<R>(search: impl FnOnce() -> R) -> R {
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            SEARCH_DEPTH.with(|depth| depth.set(depth.get() - 1));
        }
    }
    SEARCH_DEPTH.with(|depth| depth.set(depth.get() + 1));
    let _leave = Leave;
    search()
}

/// Whether the step being checked was planned by a proof search.
pub(super) fn searching() -> bool {
    SEARCH_DEPTH.with(|depth| depth.get() > 0)
}

/// The checker refused a step: not a search miss, a stop, or a failure
/// already classified as Click's.
fn checker_refusal(error: &ClickError) -> bool {
    !error.verification_stopped()
        && error.kind() == ClickErrorKind::Proof
        && matches!(error.proof_refusal(), None | Some(ProofRefusal::Tactic))
}

/// A step a search planned, kept for its report. Theorem and fact
/// applications and `close()` are retained whole and written as `click expand`
/// writes them; any other step is named by its tactic, since a refused step
/// need not be well formed (a refused `rewrite` may carry no equality).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct PlannedStep {
    tactic: &'static str,
    step: Option<std::sync::Arc<ProofStep>>,
}

impl PlannedStep {
    /// Retains what a refusal of `step` would report.
    pub(super) fn of(step: &ProofStep, tactic: &'static str) -> Self {
        let written = matches!(
            step,
            ProofStep::ApplyTheorem(_)
                | ProofStep::ApplyTheoremUsing { .. }
                | ProofStep::ApplyPlannedTheorem { .. }
                | ProofStep::ApplyFact(_)
                | ProofStep::CloseByFact
        );
        Self {
            tactic,
            step: written.then(|| std::sync::Arc::new(step.clone())),
        }
    }

    /// The step as `click expand` writes it, or its tactic name.
    pub(in crate::surface) fn text(&self) -> String {
        self.step
            .as_deref()
            .and_then(|step| ProofCertificate::from_steps(vec![step.clone()]).ok())
            .map(|certificate| {
                crate::surface::printing::format_partial_tactic_sequence(
                    &certificate.to_proof_tactics(),
                )
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
            })
            .filter(|text| !text.is_empty())
            .unwrap_or_else(|| self.tactic.to_owned())
    }
}

/// Records which planned step the checker refused. The innermost refused
/// step is the one named.
pub(super) fn record_refused_step(error: ClickError, step: PlannedStep) -> ClickError {
    if checker_refusal(&error) && error.planned_step().is_none() {
        error.with_planned_step(step)
    } else {
        error
    }
}

/// A planned step's refusal that leaves the search is Click's failure.
pub(super) fn classify_escaped(error: ClickError) -> ClickError {
    if error.planned_step().is_some() && checker_refusal(&error) {
        error.with_kind(ClickErrorKind::Internal)
    } else {
        error
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::VerificationOutcome;

    fn refused() -> ClickError {
        ClickError::new("`apply` failed").with_proof_refusal(ProofRefusal::Tactic)
    }

    #[test]
    fn an_escaped_refusal_of_a_planned_step_is_an_internal_error() {
        let error = classify_escaped(record_refused_step(
            refused(),
            PlannedStep::of(&ProofStep::CloseByFact, "close"),
        ));
        assert_eq!(error.kind(), ClickErrorKind::Internal);
        assert_eq!(
            error.verification_diagnostic().outcome(),
            VerificationOutcome::InternalError
        );
        let report = error.concise_report();
        assert!(report.starts_with("internal error:"), "{report}");
        assert!(report.contains("this is a Click defect"), "{report}");
        assert!(report.contains("planned step: close();"), "{report}");
    }

    #[test]
    fn a_search_miss_and_an_unplanned_refusal_keep_their_class() {
        let miss =
            ClickError::new("no proof found").with_proof_refusal(ProofRefusal::UnsuccessfulSearch);
        let miss = classify_escaped(record_refused_step(
            miss,
            PlannedStep::of(&ProofStep::CloseByFact, "close"),
        ));
        assert_eq!(
            miss.verification_diagnostic().outcome(),
            VerificationOutcome::UnsuccessfulSearch
        );
        let written = classify_escaped(refused());
        assert_eq!(
            written.verification_diagnostic().outcome(),
            VerificationOutcome::TacticError
        );
    }

    /// A refused `rewrite` need not carry an equality, which the step
    /// printer requires: the report names its tactic instead.
    #[test]
    fn a_planned_rewrite_is_named_by_its_tactic() {
        let rewrite = ProofStep::Rewrite(crate::surface::SyntaxProposition::Value(
            crate::surface::SyntaxTerm::IntegerLiteral("1".into()),
        ));
        assert_eq!(PlannedStep::of(&rewrite, "rewrite").text(), "rewrite");
    }

    #[test]
    fn steps_are_planned_only_inside_a_search() {
        assert!(!searching());
        within_search(|| {
            assert!(searching());
            within_search(|| assert!(searching()));
            assert!(searching());
        });
        assert!(!searching());
    }
}
