//! Smart execution search, fact transport, and theorem selection.

use super::proof_object::StepUntilTarget;
use super::*;

impl<'a> Proof<'a> {
    /// The returned-outcome rule tries a written proof of each guarantee
    /// against the facts on the returning path. Use the caller's names here:
    /// resolved match bindings need not have a source spelling.
    pub(in crate::surface::proof) fn theorem_application_surface_conclusions(
        &self,
        application: &TheoremApplication,
    ) -> Vec<SyntaxProposition> {
        let environment = match self.context.as_ref() {
            ProofContext::Pure(context) => context.theorems.environment,
            ProofContext::FixedState(context) => context.theorems.environment,
            ProofContext::Execution(context) => context.theorems.environment,
        };
        let Some(theorem) = environment.get(&application.name) else {
            return Vec::new();
        };
        if !theorem.type_parameters().is_empty()
            || theorem.parameters().len() != application.arguments.len()
        {
            return Vec::new();
        }
        let substitutions = theorem
            .parameters()
            .iter()
            .map(|parameter| parameter.name().to_owned())
            .zip(application.arguments.iter().cloned())
            .collect::<BTreeMap<_, _>>();
        theorem
            .ensures()
            .iter()
            .filter_map(|ensure| match ensure.ensure() {
                Ensure::Proposition(conclusion) => substitute_click_proposition(
                    &crate::surface::proof::theorem_application::observe_machine_parameters(
                        conclusion,
                        theorem.parameters(),
                        &substitutions,
                    ),
                    &substitutions,
                )
                .ok(),
                _ => None,
            })
            .collect()
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/proof/smart_execution.rs");
}

// Discovery methods are deliberately not methods of Proof.

// Source spelling adapters for the kernel ProofSearch interface.
mod history_equalities;
mod search;
pub(super) use search::execute_until;

#[path = "driver/theorems.rs"]
mod driver;
