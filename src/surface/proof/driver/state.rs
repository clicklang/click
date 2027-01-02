//! Source proof orchestration.
use super::*;
use crate::surface::proof::driver::ProofDriver;

/// One contract instance, kept from opening a scoped proof until its
/// certificate closes the original claim. A proof-local clause has no
/// registered target. Its kernel proposition comes from that same opening.
pub(in crate::surface::proof) struct GroupedClaim<'s> {
    surface: &'s SyntaxProposition,
    instance: ClaimInstance,
}

enum ClaimInstance {
    Registered(crate::kernel::ContractClaimGoal),
    Local(FunctionContractClaimKey, Proposition),
    #[cfg(test)]
    FixedState,
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    pub(in crate::surface::proof) fn open_grouped_claim<'s>(
        &self,
        surface: &'s SyntaxProposition,
        key: FunctionContractClaimKey,
        registered: Option<crate::kernel::ContractClaimGoal>,
    ) -> Result<(ProofScope<'a>, GroupedClaim<'s>), ClickError> {
        let Some(goal) = registered else {
            let scope = self.open_have(surface.clone())?;
            let proposition = scope
                .goal()
                .ok_or_else(|| {
                    self.proof
                        .step_error("source contract clause has no proposition")
                })?
                .clone();
            return Ok((
                scope,
                GroupedClaim {
                    surface,
                    instance: ClaimInstance::Local(key, proposition),
                },
            ));
        };
        // Preparing the registered clause selected the path, bound the result
        // and recorded its load facts. Only the nested proof can use those
        // facts. Joining the scope publishes just the checked proposition.
        let operation = |proof: &Proof<'a>| {
            proof.require_claim_inputs(&goal)?;
            let spelling = crate::surface::proof::smart_closures::observed_native_arithmetic(
                goal.proposition(),
                surface,
            );
            let mut scope = proof.begin_lowered_have(
                spelling,
                goal.proposition().clone(),
                Some(goal.introductions().to_vec()),
            )?;
            if !goal.facts().is_empty() {
                scope.body = scope.body.with_claim_lowering_facts(proof, goal.facts())?;
            }
            Ok(scope)
        };
        let scope = self.open_have_with_requirements(surface, operation)?;
        Ok((
            scope,
            GroupedClaim {
                surface,
                instance: ClaimInstance::Registered(goal),
            },
        ))
    }

    /// Completes externally owned fixed-state obligations against this frontier and
    /// exports their one structured certificate.
    ///
    /// Earlier checked descendants (notably `have` scopes) remain in the
    /// prefix. Each obligation is then independently selected and closed by
    /// an ordinary `CloseByFact` step against the accumulated persistent fact
    /// context. Certificate composition is therefore an audited terminal
    /// operation of `Proof`, not caller-owned syntax assembly.
    #[cfg(test)]
    pub(in crate::surface::proof) fn complete_fixed_state_obligations(
        &self,
        goals: &[SyntaxProposition],
    ) -> Result<ProofCertificate, ClickError> {
        let driver_proof = self.proof;
        driver_proof
            .driver()
            .complete_fixed_state_obligations_inner(
                None,
                &goals
                    .iter()
                    .map(|surface| GroupedClaim {
                        surface,
                        instance: ClaimInstance::FixedState,
                    })
                    .collect::<Vec<_>>(),
            )
            .map(|(certificate, _)| certificate)
    }

    /// Completes the obligations with a certificate relative to `since`.
    ///
    /// An evolving outcome proof carries every earlier drained tactic in its
    /// lineage; those steps are recorded by their own tactics, so the grouped
    /// closure exports only the scope and closer work performed after the
    /// caller's checkpoint. A fresh grouped root passes its own root
    /// checkpoint and the two forms agree.
    pub(in crate::surface::proof) fn complete_fixed_state_obligations_since(
        &self,
        since: &ProofCheckpoint<'a>,
        goals: &[GroupedClaim<'_>],
    ) -> Result<
        (
            ProofCertificate,
            Vec<crate::kernel::proof::CheckedProposition>,
        ),
        ClickError,
    > {
        let driver_proof = self.proof;
        driver_proof
            .driver()
            .complete_fixed_state_obligations_inner(Some(since), goals)
    }

    pub(in crate::surface::proof) fn complete_fixed_state_obligations_inner(
        &self,
        since: Option<&ProofCheckpoint<'a>>,
        goals: &[GroupedClaim<'_>],
    ) -> Result<
        (
            ProofCertificate,
            Vec<crate::kernel::proof::CheckedProposition>,
        ),
        ClickError,
    > {
        let driver_proof = self.proof;
        if goals.is_empty() {
            return Err(driver_proof
                .step_error("fixed-state obligation completion requires at least one goal"));
        }
        let fixed_state_context =
            matches!(driver_proof.context.as_ref(), ProofContext::FixedState(_))
                && matches!(
                    driver_proof.focused_obligation(),
                    Some(Obligation::Frontier(_))
                );
        let outcome_frontier = matches!(
            driver_proof.focused_obligation(),
            Some(Obligation::FunctionOutcome(_))
        );
        if !fixed_state_context && !outcome_frontier {
            return Err(driver_proof
                .step_error("fixed-state obligations require an open fixed-state proof context"));
        }
        let mut steps = match since {
            Some(since) => driver_proof.certificate_since(since)?.steps().to_vec(),
            None => driver_proof.certificate().steps().to_vec(),
        };
        let mut checked_propositions = Vec::with_capacity(goals.len());
        for GroupedClaim { surface, instance } in goals {
            let focused = match instance {
                ClaimInstance::Registered(form) => self.open_contract_claim(form, surface)?,
                ClaimInstance::Local(key, proposition) => driver_proof
                    .focus_fixed_state_goal_for_cell(
                        proposition.clone(),
                        Some((*surface).clone()),
                        None,
                        Some(key),
                    )?,
                #[cfg(test)]
                ClaimInstance::FixedState => {
                    driver_proof.focus_fixed_state_surface_goal(surface)?
                }
            };
            let closer = focused.driver().apply_step(ProofStep::CloseByFact)?;
            checked_propositions.push(closer.completed_proposition()?);
            steps.extend_from_slice(closer.certificate().steps());
        }
        Ok((ProofCertificate::from_steps(steps)?, checked_propositions))
    }
}
