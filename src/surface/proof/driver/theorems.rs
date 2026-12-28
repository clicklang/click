//! Source proof orchestration.
use super::*;
use crate::surface::proof::driver::ProofDriver;

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Use established antecedents directly and retain proofs for open ones.
    pub(in crate::surface::proof) fn apply_fact_application(
        &self,
        fact: &SyntaxProposition,
    ) -> Result<Proof<'a>, ClickError> {
        let (antecedents, _) =
            crate::surface::proof::driver::fact_application_parts(self.proof.fact_spelling(fact));
        if antecedents.is_empty() {
            return Err(self
                .proof
                .step_error("`apply(fact)` requires an implication fact"));
        }
        let step = ProofStep::ApplyFact(fact.clone());
        let direct = self.apply_step(step.clone());
        if direct.is_ok() || implicit_solve_disabled() {
            return direct;
        }
        // A failed direct application can mean the implication itself
        // is missing. Only an available implication has antecedents to prove.
        let source = self
            .proof
            .lower_cited_surface_proposition(fact, "`apply` fact")?;
        if !self.proof.facts().contains_quantified_identity(&source) {
            return direct.map_err(|error| {
                error.with_missing_tactic_requirement(
                    crate::surface::printing::source_click_proposition(fact),
                )
            });
        }
        let mut current = self.proof.clone();
        let mut residual = &source;
        for antecedent in &antecedents {
            let Proposition::Implies(lowered, consequent) = residual else {
                return direct;
            };
            residual = consequent;
            if current.facts().pure_known_available(lowered) {
                continue;
            }
            let spelling = if self.proof.named_fact(fact).is_some() {
                current.structural_goal_spelling(lowered).ok_or_else(|| {
                    current.step_error("cannot spell the captured implication antecedent here")
                })?
            } else {
                antecedent.clone()
            };
            let scope = current.driver().open_have(spelling)?;
            let Some(closed) = scope.driver().try_solve_closure()? else {
                return Err(scope
                    .body()
                    .step_error(format!(
                        "`apply(fact)` has an unproved antecedent: `{}`",
                        crate::surface::printing::source_click_proposition(antecedent)
                    ))
                    .with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch));
            };
            current = closed.join()?;
        }
        current.driver().apply_step(step)
    }

    /// Retain an application's evaluated arguments and instantiated result,
    /// then prove its argument and premise obligations before publication.
    pub(in crate::surface::proof) fn apply_theorem_application(
        &self,
        application: &TheoremApplication,
    ) -> Result<Proof<'a>, ClickError> {
        if !matches!(self.proof.context.as_ref(), ProofContext::Execution(_))
            || !self.proof.is_at_function_exit()
            || self.proof.focused_outcome_data().is_some()
        {
            let step = ProofStep::ApplyTheorem(application.clone());
            return self.observe_step(step, false, |_| {
                self.apply_prepared_theorem(application, !implicit_solve_disabled())
            });
        }
        // The kernel's population law has no declared requirements to
        // instantiate: its one premise is the written population count, so it
        // applies at an exit that still holds several outcomes.
        let driver_proof = self.proof;
        let Some(step) =
            crate::surface::proof::theorem_application::population_member_count_zero_step(
                application,
            )
        else {
            return Err(driver_proof.step_error(
                "theorem application requires a result-sensitive fixed-state proof after function exit",
            ));
        };
        driver_proof
            .driver()
            .apply_selected_theorem_application(step)
    }

    /// Check the ordinary source steps planned by the closer for a range fold.
    pub(in crate::surface::proof) fn apply_range_fold_steps(
        &self,
        steps: Vec<ProofStep>,
    ) -> Result<Proof<'a>, ClickError> {
        let mut current = self.proof.clone();
        for step in steps {
            current = if let ProofStep::ApplyTheorem(application) = &step {
                current.driver().apply_theorem_application(application)?
            } else {
                current.driver().apply_step(step)?
            };
        }
        Ok(current)
    }

    /// Both introducing and applying an induction hypothesis can require
    /// premises. Prove them in the preceding scope and retain their proofs
    /// before the checked step. Certificate replay never searches.
    pub(in crate::surface::proof) fn apply_induction_application(
        &self,
        step: ProofStep,
    ) -> Result<Proof<'a>, ClickError> {
        if implicit_solve_disabled() {
            return self.apply_step(step);
        }

        let mut current = self.proof.clone();
        let mut proved = std::collections::HashSet::new();
        loop {
            let refusal = match current.driver().apply_step(step.clone()) {
                Ok(applied) => return Ok(applied),
                Err(refusal) => refusal,
            };
            let Some(requirement) = refusal.unresolved_requirement() else {
                return Err(refusal);
            };
            let Some(spelling) = current.requirement_surface(requirement, &step)? else {
                return Err(refusal);
            };
            if !proved.insert(spelling.surface.clone()) {
                return Err(refusal);
            }
            current = current.driver().prove_application_obligation(
                spelling.surface,
                None,
                true,
                |_| refusal,
            )?;
        }
    }

    /// An application's missing fact is an ordinary nested proof. Retaining
    /// the joined scope makes the same application replay using checked facts.
    pub(in crate::surface::proof) fn prove_application_obligation(
        &self,
        surface: SyntaxProposition,
        kernel: Option<Proposition>,
        allow_solve: bool,
        refusal: impl FnOnce(&Proof<'a>) -> ClickError,
    ) -> Result<Proof<'a>, ClickError> {
        let scope = match kernel {
            Some(goal) => self.open_have_kernel(goal, surface)?,
            None => self.open_have(surface)?,
        };
        if let Ok(closed) = scope.driver().apply_step(ProofStep::CloseByFact) {
            return closed.join();
        }
        if !allow_solve {
            return Err(refusal(scope.body()));
        }
        let _timing = crate::surface::proof::timing::TacticTiming::implicit_solve();
        let _origin = crate::surface::proof_trace::TraceOrigin::enter(Some("implicit solve"));
        let Some(closed) = scope.driver().try_solve_closure()? else {
            return Err(refusal(scope.body())
                .with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch));
        };
        closed.join()
    }

    /// Apply the theorem after checking its own instantiated requirements.
    /// Certificate replay calls this with solving disabled.
    pub(in crate::surface::proof) fn apply_prepared_theorem(
        &self,
        application: &TheoremApplication,
        allow_solve: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let mut prepared = self.proof.prepare_theorem_application(application)?;
        let current =
            self.prove_theorem_obligations(application, &prepared.obligations, allow_solve)?;
        let generic_instance = prepared.generic_instance.take();
        let applied = current.finish_prepared_theorem_application(prepared, application)?;
        Ok(current.driver().spell_applied_conclusions(
            application,
            generic_instance.as_deref(),
            applied,
        ))
    }

    /// Proves the obligations of an application this proof has yet to make,
    /// so that the application then finds each as a fact.
    pub(in crate::surface::proof) fn prove_theorem_premises(
        &self,
        application: &TheoremApplication,
    ) -> Result<Proof<'a>, ClickError> {
        let prepared = self.proof.prepare_theorem_application(application)?;
        self.prove_theorem_obligations(application, &prepared.obligations, true)
    }

    fn prove_theorem_obligations(
        &self,
        application: &TheoremApplication,
        obligations: &[UnresolvedRequirement],
        allow_solve: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let mut current = self.proof.clone();
        let step = ProofStep::ApplyTheorem(application.clone());
        for requirement in obligations {
            if current.theorem_obligation_available(requirement) {
                continue;
            }
            let surface = current
                .requirement_surface(requirement, &step)?
                .ok_or_else(|| {
                    current.step_error("theorem application obligation has no Surface form")
                })?
                .surface;
            current = current.driver().prove_application_obligation(
                surface.clone(),
                None,
                allow_solve,
                |body| {
                    let goal = crate::surface::printing::source_click_proposition(&surface);
                    let mut message = format!(
                        "theorem `{}` has an unproved obligation: `{goal}`",
                        application.name,
                    );
                    if let Some(source) = &requirement.theorem_source {
                        let detail = super::super::theorem_application::describe_theorem_requirement_instantiation(
                            source.index, &source.clause, &source.bindings, &goal,
                        );
                        message.push('\n');
                        message.push_str(&detail);
                    }
                    body.step_error(message)
                },
            )?;
        }
        Ok(current)
    }

    pub(in crate::surface::proof) fn apply_selected_theorem_application(
        &self,
        step: ProofStep,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        driver_proof.driver().apply_step(step).map_err(|error| {
            driver_proof.step_error(format!(
                "theorem search selected a simple candidate that Proof rejected: {}",
                error.raw_summary()
            ))
        })
    }
}
