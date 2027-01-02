//! Source proof orchestration.
use super::*;
use crate::surface::proof::driver::ProofDriver;
use crate::surface::proof::proof_object::RangeFoldLaw;
use crate::surface::proof::smart_closures::CitedPremise;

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
        let cited = self.cite_premise(fact, "`apply` fact")?;
        let direct = self.apply_cited_fact(&cited, None);
        if direct.is_ok() || implicit_solve_disabled() {
            return direct;
        }
        // A failed direct application can mean the implication itself
        // is missing. Only an available implication has antecedents to prove.
        if !self
            .proof
            .facts()
            .contains_quantified_identity(&cited.kernel)
        {
            return direct.map_err(|error| {
                error.with_missing_tactic_requirement(
                    crate::surface::printing::source_click_proposition(fact),
                )
            });
        }
        let mut current = self.proof.clone();
        let mut residual = &cited.kernel;
        for antecedent in &antecedents {
            let Proposition::Implies(lowered, consequent) = residual else {
                return direct;
            };
            residual = consequent;
            if current.facts().pure_known_available(lowered) {
                continue;
            }
            let spelling = if self.proof.named_fact(fact).is_some() {
                current
                    .structural_proposition_candidate(lowered)
                    .ok_or_else(|| {
                        current.step_error("cannot spell the captured implication antecedent here")
                    })?
            } else {
                antecedent.clone()
            };
            let scope = current
                .driver()
                .open_have_kernel(lowered.as_ref().clone(), spelling)?;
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
        current.driver().apply_cited_fact(&cited, None)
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

    /// Apply the library law, then check its named consequence. The
    /// reveal supplies the actual prefix at this proof state, including
    /// the endpoint used to instantiate the step. The generated `have`
    /// only succeeds if the resulting equality follows by fact lookup.
    pub(in crate::surface::proof) fn apply_range_fold_law(
        &self,
        law: RangeFoldLaw,
        whole: &crate::kernel::SharedIntegerTerm,
        initial: &crate::kernel::SharedIntegerTerm,
    ) -> Result<(Proof<'a>, CitedPremise), ClickError> {
        use crate::kernel::IntegerComparisonOperator as Op;
        let (proof, right) = if let Some(prefix) = law.prefix {
            let (proof, equation) = self.reveal_function(&prefix, None)?;
            let Some((Op::Equal, [prior, definition], true)) =
                equation.kernel.written_integer_comparison()
            else {
                return Err(
                    proof.step_error("the prefix reveal did not produce an Integer equation")
                );
            };
            let crate::kernel::IntegerNode::Fold(fold) = definition.node() else {
                return Err(proof.step_error("the prefix did not reveal a range fold"));
            };
            let parts = fold
                .integer_parts()
                .map_err(|reason| proof.step_error(reason))?;
            let next = parts.step_at_end(&prior).ok_or_else(|| {
                proof.step_error("cannot substitute the prefix value into the fold step")
            })?;
            (proof, next)
        } else {
            (self.proof.clone(), initial.clone())
        };
        let applied = proof.driver().apply_theorem_application(&law.application)?;
        applied.driver().have_by_fact(CitedPremise {
            kernel: Proposition::condition_is(Op::Equal.written(whole.clone(), right), true),
            spelling: law.conclusion,
        })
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
            let (_, opened) = spelling.open_observed(requirement);
            current = opened?
                .driver()
                .prove_application_obligation(true, |_| refusal)?;
        }
    }

    /// Apply the theorem after checking its own instantiated requirements.
    /// Certificate replay calls this with solving disabled.
    pub(in crate::surface::proof) fn apply_prepared_theorem(
        &self,
        application: &TheoremApplication,
        allow_solve: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let prepared = self.proof.prepare_theorem_application(application)?;
        let current =
            self.prove_theorem_obligations(application, &prepared.obligations, allow_solve)?;
        current.finish_prepared_theorem_application(prepared, application)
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
            let spelling = current
                .requirement_surface(requirement, &step)?
                .ok_or_else(|| {
                    current.step_error("theorem application obligation has no Surface form")
                })?;
            let (surface, opened) = spelling.open_observed(requirement);
            current = opened?.driver().prove_application_obligation(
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

impl<'p, 'a> ProofDriver<'p, ProofScope<'a>> {
    /// An application's missing fact is an ordinary nested proof. Retaining
    /// the joined scope makes the same application replay using checked facts.
    pub(in crate::surface::proof) fn prove_application_obligation(
        &self,
        allow_solve: bool,
        refusal: impl FnOnce(&Proof<'a>) -> ClickError,
    ) -> Result<Proof<'a>, ClickError> {
        if let Ok(closed) = self.apply_step(ProofStep::CloseByFact) {
            return closed.join();
        }
        if !allow_solve {
            return Err(refusal(self.proof.body()));
        }
        let _timing = crate::surface::proof::timing::TacticTiming::implicit_solve();
        let _origin = crate::surface::proof_trace::TraceOrigin::enter(Some("implicit solve"));
        let Some(closed) = self.try_solve_closure()? else {
            return Err(refusal(self.proof.body())
                .with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch));
        };
        closed.join()
    }
}
