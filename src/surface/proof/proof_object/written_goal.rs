//! The focused goal as its author wrote it, for messages only.
//!
//! A goal that came from a written claim keeps the author's spelling so a
//! refusal can quote it. Proof code decides from the kernel goal and spells
//! a written step by raising it (`Proof::goal_spelling`); it never reads this
//! record. The wrapper enforces that: outside this module it yields only
//! printed text and the one shape test a refusal reason needs.

use super::*;

/// The author's spelling of the focused goal, readable only as text.
#[derive(Clone, Copy)]
pub(in crate::surface::proof) struct WrittenGoal<'p>(&'p SyntaxProposition);

impl<'p> WrittenGoal<'p> {
    pub(super) fn new(surface: &'p SyntaxProposition) -> Self {
        Self(surface)
    }

    /// The source spelling a reparse reads back.
    pub(in crate::surface::proof) fn source_text(self) -> String {
        crate::surface::printing::source_click_proposition(self.0)
    }

    /// The spelling as the author wrote it.
    pub(in crate::surface::proof) fn authored_text(self) -> String {
        crate::surface::printing::authored_click_proposition(self.0)
    }

    /// The spelling a diagnostic description uses.
    pub(in crate::surface::proof) fn diagnostic_text(self) -> String {
        crate::surface::diagnostics::describe_click_proposition(self.0)
    }

    /// Whether the author wrote a loadable range, `loadable(p[a..b])`.
    pub(in crate::surface::proof) fn names_loadable_range(self) -> bool {
        matches!(
            self.0,
            SyntaxProposition::Loadable { segment } if segment.surface_range().is_some()
        )
    }

    /// The source spelling, when it is valid source and lowers in `proof`'s
    /// context to `proposition`.
    pub(in crate::surface::proof) fn source_text_lowering_to(
        self,
        proof: &Proof<'_>,
        proposition: &Proposition,
    ) -> Option<String> {
        checked_source_text(proof, self.0, proposition)
    }
}

/// `surface`'s source spelling, when it is valid source and lowers in
/// `proof`'s context to `proposition`.
pub(super) fn checked_source_text(
    proof: &Proof<'_>,
    surface: &SyntaxProposition,
    proposition: &Proposition,
) -> Option<String> {
    let text = valid_source_text(surface)?;
    let lowered = proof.lower_proposition_spelling(surface).ok()?;
    crate::kernel::fact_stability::same_up_to_binders(&lowered, proposition).then_some(text)
}

/// `surface`'s source spelling, when it holds no generated name and reads
/// back as source tokens.
pub(super) fn valid_source_text(surface: &SyntaxProposition) -> Option<String> {
    let text = crate::surface::printing::source_click_proposition(surface);
    (!text.contains("__click_") && crate::surface::parser::has_valid_source_tokens(&text))
        .then_some(text)
}
