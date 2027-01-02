//! Proof script orchestration; explicit operations remain on Proof.
use super::local_predicate_unfold::PredicateExpansion;
use super::*;
use crate::surface::proof::driver::ProofDriver;
use crate::surface::proof::smart_closures::{CitedPremise, SelectedPremises};
use crate::surface::proof::surface_certificates::{InstanceWitness, IntroducedBinder};

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Resolve a written citation at the instruction's proof point. Search
    /// and the explicit check use the same kernel premise from here on.
    pub(in crate::surface::proof) fn cite_premise(
        &self,
        spelling: &SyntaxProposition,
        description: &str,
    ) -> Result<CitedPremise, ClickError> {
        Ok(CitedPremise {
            kernel: self
                .proof
                .lower_cited_surface_proposition(spelling, description)?,
            spelling: spelling.clone(),
        })
    }

    pub(in crate::surface::proof) fn cite_premises(
        &self,
        spellings: &[SyntaxProposition],
        description: &str,
    ) -> Result<Vec<CitedPremise>, ClickError> {
        spellings
            .iter()
            .map(|p| self.cite_premise(p, description))
            .collect()
    }

    /// Checks one explicit proof step and atomically returns the checked
    /// successor with that exact step retained as evidence.
    ///
    /// Failure allocates no reachable successor: `self` and all of its other
    /// descendants continue to share the unchanged ancestor state.
    pub(in crate::surface::proof) fn apply_step(
        &self,
        step: ProofStep,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        driver_proof.driver().apply_step_with_origin(step, None)
    }

    /// Applies a step while retaining its source occurrence for any ordered
    /// terminal work the checked transition has to schedule. The source site
    /// affects diagnostics and finalization order only; the certificate node
    /// remains exactly the supplied `ProofStep`.
    pub(in crate::surface::proof::proof_object) fn apply_step_with_origin(
        &self,
        step: ProofStep,
        origin: Option<ProofStepOrigin>,
    ) -> Result<Proof<'a>, ClickError> {
        self.observe_step(step, false, |step| {
            self.apply_step_with_origin_inner(step, origin)
        })
    }

    /// The checked opening of a source intro block is explicit even when the
    /// rest of the block contains automation.
    pub(in crate::surface::proof) fn apply_scoped_intro_step(
        &self,
        step: ProofStep,
    ) -> Result<Proof<'a>, ClickError> {
        let written = !self.proof.site().is_generated();
        self.observe_step(step, written, |step| {
            self.apply_step_with_origin_inner(step, None)
        })
    }

    /// Retain diagnostics, tracing and resource deltas for an already prepared
    /// operation without evaluating its inputs again.
    pub(in crate::surface::proof) fn observe_step(
        &self,
        step: ProofStep,
        written: bool,
        apply: impl FnOnce(ProofStep) -> Result<Proof<'a>, ClickError>,
    ) -> Result<Proof<'a>, ClickError> {
        self.observe_step_result(step, written, |step| apply(step).map(|proof| (proof, ())))
            .map(|(proof, ())| proof)
    }

    /// A caller may also need the checked result of this particular step.
    /// Return it alongside the successor, without adding a transient slot
    /// to every execution state or searching the successor's facts.
    fn observe_step_result<T>(
        &self,
        step: ProofStep,
        written: bool,
        apply: impl FnOnce(ProofStep) -> Result<(Proof<'a>, T), ClickError>,
    ) -> Result<(Proof<'a>, T), ClickError> {
        let driver_proof = self.proof;
        let read_checkpoint = crate::surface::proof_trace::enabled_for(driver_proof.claim_label())
            .then(|| {
                driver_proof
                    .focused_branch()
                    .map(|branch| branch.state.facts.assumptions().read_equality_checkpoint())
            })
            .flatten();
        let tactic = proof_step_source_name(&step);
        let call_source = crate::surface::proof_trace::enabled_for(driver_proof.claim_label())
            .then(|| driver_proof.trace_call_source(&step))
            .flatten();
        let chosen = (crate::surface::proof_trace::enabled_for(driver_proof.claim_label())
            && crate::surface::proof_trace::smart_origin().is_some())
        .then(|| chosen_step_text(&step))
        .flatten();
        // A `have` is observed when its checked facts enter the enclosing scope.
        let audits_step = crate::surface::proof::raise_lower_audit::enabled()
            && !matches!(&step, ProofStep::Have { .. });
        // A step a search planned is named if the checker refuses it.
        let planned = crate::surface::proof::planned_steps::searching()
            .then(|| crate::surface::proof::planned_steps::PlannedStep::of(&step, tactic));
        let result = apply(step).map_err(|error| {
            let error = driver_proof
                .attach_step_diagnostic(error)
                .with_failed_tactic(tactic);
            match planned {
                Some(step) => {
                    crate::surface::proof::planned_steps::record_refused_step(error, step)
                }
                None => error,
            }
        });
        let result = result.and_then(|(next, output)| {
            // A tactic may construct its resource result under temporary
            // assumptions. Commit its occurrence delta to the checked branch
            // once, while the input and output states are both available.
            if let Some(previous) = driver_proof.focused_resources()
                && let Some(updated) = next.focused_resources()
            {
                updated.publish_memory_changes_from(previous, next.facts().assumptions());
            }
            // Fact admission or resource changes can consume the last unit
            // after the transport checker returned. Its checked delta still
            // carries the exact goal. Do not report the outer C goal.
            if tactic == "transport"
                && let Err(error) = check_verification_deadline()
            {
                return Err(driver_proof.attach_transport_budget_diagnostic(error, &next));
            }
            Ok((next, output))
        });
        if let Ok((next, _)) = &result
            && crate::surface::proof_trace::enabled_for(driver_proof.claim_label())
            && !Arc::ptr_eq(&driver_proof.node, &next.node)
        {
            driver_proof.record_checked_trace_step(
                next,
                tactic,
                call_source,
                chosen,
                8,
                read_checkpoint.as_ref(),
            );
        }
        if let Ok((next, _)) = &result
            && crate::surface::proof::raise_lower_census::enabled()
            && !Arc::ptr_eq(&driver_proof.node, &next.node)
        {
            driver_proof.record_raise_lower_census(next, tactic, written);
        }
        if let Ok((next, _)) = &result
            && audits_step
            && !Arc::ptr_eq(&driver_proof.node, &next.node)
        {
            driver_proof.record_raise_lower_audit(next, tactic);
        }
        result
    }

    fn apply_step_with_origin_inner(
        &self,
        step: ProofStep,
        origin: Option<ProofStepOrigin>,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        #[cfg(test)]
        CHECKED_HAVE_OPERATIONS.with(|count| count.set(count.get() + 1));
        // Diagnostics from this step, and from every scope it opens, name the
        // source occurrence the driver is checking rather than a tree depth.
        // A generated tactic has no source occurrence (`usize::MAX`) and is
        // addressed by nothing, so there is no site to move to for it.
        if let Some(origin) = origin
            && origin.source_index != usize::MAX
            && !driver_proof
                .site()
                .addresses_source_tactic(origin.source_index)
        {
            return driver_proof
                .at_source_tactic(origin.source_index)
                .driver()
                .apply_step_with_origin(step, Some(origin));
        }
        self.ensure_focused_goal(&step)?;

        // A witness for several binders instantiates them in the order
        // written and is recorded as the one step that was written.
        if let ProofStep::Witness(witness) = &step
            && !witness.is_single()
        {
            let mut current = driver_proof.clone();
            let mut has_range = false;
            for single in witness.singles() {
                has_range |= current
                    .goal()
                    .is_some_and(crate::surface::proof::proof_object::bounded_existential);
                current = current
                    .driver()
                    .apply_step_with_origin_inner(ProofStep::Witness(single), None)?;
            }
            // Keep intervening proofs of range bounds in the certificate.
            if has_range {
                return Ok(current);
            }
            return Ok(Proof {
                site: driver_proof.site.clone(),
                context: driver_proof.context.clone(),
                state: current.state.clone(),
                node: ProofNode::step_child(
                    &driver_proof.node,
                    current.focused_branch_id(),
                    Arc::new(step),
                ),
            });
        }
        if let ProofStep::CloseInvariantsBy(body) = &step {
            return driver_proof.driver().apply_close_invariants_body(
                &body.to_proof_tactics(),
                None,
                false,
            );
        }
        if !super::execution_statements::implicit_solve_disabled()
            && matches!(
                &step,
                ProofStep::Reveal(_)
                    | ProofStep::UnfoldResource(_)
                    | ProofStep::DestroyResource(_)
                    | ProofStep::UnfoldWitnesses { .. }
            )
        {
            // The outer dispatcher records this accepted operation once.
            // Probes and retries must not re-enter its census/trace wrapper.
            return driver_proof
                .driver()
                .with_proved_lowering_requirements(&step, |proof| {
                    proof
                        .driver()
                        .apply_step_with_origin_inner(step.clone(), None)
                });
        }
        if let ProofStep::Have {
            name,
            proposition,
            proof,
        } = &step
        {
            return driver_proof
                .driver()
                .apply_named_have_step(name.clone(), proposition, proof);
        }
        // A certificate checked step by step, such as an obligation proof in
        // a `step` or `fold` `by` body, carries `both` as its checked arms.
        if matches!(step, ProofStep::Both { .. } | ProofStep::All(_)) {
            return driver_proof
                .driver()
                .apply_all_source(&step.to_proof_tactic(), false);
        }
        // A bare `fold` is checked as a bare step is: its fast path, then the
        // implicit `close()` for each body fact it leaves open.
        if matches!(
            step,
            ProofStep::FoldResource(_) | ProofStep::CreateResource(_)
        ) {
            return driver_proof.driver().apply_bare_statement_step(step);
        }
        if let ProofStep::StepProved { step: inner, proof } = &step {
            return match proof {
                StepProofCertificate::By(body) => {
                    driver_proof.driver().apply_step_with_obligation_proofs(
                        inner.as_ref().clone(),
                        None,
                        &mut |_, scope, _, _| Self::finish_have_step(scope, body),
                    )
                }
                StepProofCertificate::Requires(certificates) => {
                    let entries = certificates
                        .iter()
                        .map(|entry| (entry.label.clone(), entry.proposition.clone()))
                        .collect::<Vec<_>>();
                    driver_proof.driver().apply_step_with_obligation_proofs(
                        inner.as_ref().clone(),
                        Some(&entries),
                        &mut |_, scope, _, index| {
                            let body = &certificates[index.expect("a `requires` entry")].proof;
                            Self::finish_have_step(scope, body)
                        },
                    )
                }
            };
        }
        if let ProofStep::ApplyTheorem(application) = &step {
            return driver_proof
                .driver()
                .apply_prepared_theorem(application, false);
        }
        driver_proof
            .driver()
            .apply_step_without_outcome_wrapping(step)
    }

    fn ensure_focused_goal(&self, step: &ProofStep) -> Result<(), ClickError> {
        if self.proof.focused_discharged() {
            return Err(self.proof.step_error(format!(
                "the goal was already proved by the previous step, so this `{}` has nothing left to prove; you can delete this line",
                proof_step_source_name(step)
            )));
        }
        Ok(())
    }

    /// Attach the spelling to the checked successor, on the branch that
    /// supplied the evidence. The step is never interpreted here.
    fn record_checked_step(&self, step: ProofStep, state: KernelProofHandle) -> Proof<'a> {
        let proof = self.proof;
        Proof {
            site: proof.site.clone(),
            context: proof.context.clone(),
            state,
            node: ProofNode::step_child(&proof.node, proof.focused_branch_id(), Arc::new(step)),
        }
    }

    /// Search already lowered these citations. Keep exactly their
    /// spellings in the certificate and pass their typed identities once.
    pub(in crate::surface::proof) fn apply_cited_uintn(
        &self,
        premises: &[CitedPremise],
    ) -> Result<Proof<'a>, ClickError> {
        let step = ProofStep::CheckUintn(CitedPremise::spellings(premises));
        self.observe_step(step, false, |step| {
            self.apply_unsigned_comparison(step, premises)
        })
    }

    fn apply_unsigned_comparison(
        &self,
        step: ProofStep,
        premises: &[CitedPremise],
    ) -> Result<Proof<'a>, ClickError> {
        let proof = self.proof;
        let claims = premises
            .iter()
            .map(|p| p.kernel.clone())
            .collect::<Vec<_>>();
        let state = proof
            .state
            .apply_uintn(&claims)
            .map_err(|msg| proof.step_error(msg))?;
        Ok(self.record_checked_step(step, state))
    }

    /// Instantiate the definition in this proof state, including any
    /// evaluation requirements of its arguments. Return the checked equation
    /// even when it was already available before the reveal.
    pub(in crate::surface::proof) fn reveal_function(
        &self,
        application: &ClickFunctionApplication,
        point: Option<&ProgramPointSelector>,
    ) -> Result<(Proof<'a>, CitedPremise), ClickError> {
        let call = SyntaxProposition::PredicateCall {
            name: application.name.clone(),
            arguments: application.arguments.clone(),
        };
        let target = match point {
            Some(selector) => SyntaxProposition::At {
                selector: selector.clone(),
                proposition: Box::new(call),
            },
            None => call,
        };
        self.observe_step_result(ProofStep::Reveal(target), false, |step| {
            self.ensure_focused_goal(&step)?;
            // Replay must resolve to the same kind of declaration.
            if self
                .proof
                .predicate_definitions()
                .predicates
                .get(&application.name)
                .is_some()
            {
                return Err(self.proof.step_error("expected a function in this reveal"));
            }
            let reveal = |proof: &Proof<'a>| {
                let (transition, equation) =
                    proof.apply_function_definition_at(application, point)?;
                let state = proof.publish_checked_transition(transition)?;
                Ok((
                    proof.driver().record_checked_step(step.clone(), state),
                    equation,
                ))
            };
            if super::execution_statements::implicit_solve_disabled() {
                reveal(self.proof)
            } else {
                self.with_proved_lowering_requirements(&step, reveal)
            }
        })
    }

    /// A reveal of the selected application produces both its body and the
    /// implication used to fold it. Neither one is selected again by name.
    pub(in crate::surface::proof) fn apply_cited_reveal(
        &self,
        source: &CitedPremise,
    ) -> Result<(Proof<'a>, PredicateExpansion), ClickError> {
        let step = ProofStep::Reveal(source.spelling.clone());
        self.observe_step_result(step, false, |step| {
            self.ensure_focused_goal(&step)?;
            let (transition, expansion) = self
                .proof
                .reveal_selected_predicate(&source.spelling, &source.kernel)?;
            let state = self.proof.publish_checked_transition(transition)?;
            Ok((self.record_checked_step(step, state), expansion))
        })
    }

    /// A retry can only repeat a statement, with the same contract
    /// selection if one was supplied.
    pub(in crate::surface::proof) fn retry_statement(
        &self,
        contract: Option<&crate::surface::ContractApplication>,
    ) -> Result<Proof<'a>, ClickError> {
        self.apply_step(
            contract
                .cloned()
                .map_or(ProofStep::Step, ProofStep::StepContract),
        )
    }

    /// Observe exactly the selected memory range. Recording the step
    /// does not require another evaluation of its endpoints.
    pub(in crate::surface::proof) fn observe_selected_memory(
        &self,
        descriptor: &crate::surface::proof::smart_closures::CitedResource,
    ) -> Result<Proof<'a>, ClickError> {
        let (Resource::Memory(range), ResourceSubject::Memory(segment)) =
            (&descriptor.kernel, &descriptor.spelling)
        else {
            return Err(self
                .proof
                .step_error("memory observation requires one memory range"));
        };
        let step = ProofStep::ObserveResource(ResourceClause::ViewMemory(segment.clone()));
        self.observe_step(step, false, |step| {
            self.ensure_focused_goal(&step)?;
            let transition = self.proof.observe_selected_range(range, segment)?;
            let state = self.proof.publish_checked_transition(transition)?;
            Ok(self.record_checked_step(step, state))
        })
    }

    /// Open the selected composite at the frontier. An instance with
    /// matching arguments still competes with the ordinary supplier.
    pub(in crate::surface::proof) fn unfold_selected_resource(
        &self,
        selected: ResourceFact,
        source: ResourceClause,
    ) -> Result<Proof<'a>, ClickError> {
        self.observe_step(ProofStep::UnfoldResource(source), false, |step| {
            self.ensure_focused_goal(&step)?;
            let ProofStep::UnfoldResource(source) = &step else {
                unreachable!()
            };
            let unfold = |proof: &Proof<'a>| {
                let mut head = UnfoldHead {
                    resolved: source.clone(),
                    source,
                    selected: Some(selected.clone()),
                };
                let transition = match proof.try_unfold_instance_by_arguments(&mut head, &[])? {
                    Some(transition) => transition,
                    None => proof.apply_execution_resource_unfold(head, &[])?,
                };
                let state = proof.publish_checked_transition(transition)?;
                Ok(proof.driver().record_checked_step(step.clone(), state))
            };
            if super::execution_statements::implicit_solve_disabled() {
                unfold(self.proof)
            } else {
                self.with_proved_lowering_requirements(&step, unfold)
            }
        })
    }

    /// Check an existential using a value from this proof. Keep its
    /// spelling for the witness instruction in the certificate.
    pub(in crate::surface::proof) fn apply_selected_witness(
        &self,
        witness: &InstanceWitness,
    ) -> Result<Proof<'a>, ClickError> {
        let step = ProofStep::Witness(ProofWitness::single(witness.spelling.clone()));
        self.observe_step(step, false, |step| {
            self.ensure_focused_goal(&step)?;
            let transition = self.proof.refine_selected_witness(witness)?;
            self.finish_witness(step, transition)
        })
    }

    /// Return both the opened body and the exact binder used for it.
    pub(in crate::surface::proof) fn apply_cited_obtain(
        &self,
        source: &CitedPremise,
        name: String,
        ty: ClickType,
    ) -> Result<(Proof<'a>, (Proposition, IntroducedBinder)), ClickError> {
        let binder = SurfaceBinder::from(&name);
        let step = ProofStep::LetSatisfy(ProofLetSatisfy {
            bindings: vec![(name, Some(ty))],
            proposition: source.spelling.clone(),
        });
        self.observe_step_result(step, false, |step| {
            self.ensure_focused_goal(&step)?;
            let ProofStep::LetSatisfy(binding) = &step else {
                unreachable!()
            };
            let prepared = self
                .proof
                .prepare_opening_with(binding, || Ok(source.kernel.clone()))?;
            let [(body, variable, sort)] = prepared.opened.as_slice() else {
                return Err(self
                    .proof
                    .step_error("expected one checked existential opening"));
            };
            let transition = self.proof.attach_opening(binding, &prepared)?;
            let state = self.proof.publish_checked_transition(transition)?;
            Ok((
                self.record_checked_step(step, state),
                (
                    body.clone(),
                    IntroducedBinder {
                        variable: *variable,
                        name: binder,
                        sort: sort.clone(),
                    },
                ),
            ))
        })
    }

    /// Return the kernel's actual witness with its local name. The witness
    /// can specialize other universals without evaluating a name as source.
    pub(in crate::surface::proof) fn introduce_variable(
        &self,
        rename: Option<SurfaceBinder>,
    ) -> Result<(Proof<'a>, IntroducedBinder), ClickError> {
        let step = rename
            .clone()
            .map_or(ProofStep::Intro, ProofStep::IntroBinder);
        self.observe_step_result(step, false, |step| {
            self.ensure_focused_goal(&step)?;
            let Some(Proposition::ForAll { sort, .. }) = self.proof.goal() else {
                return Err(self.proof.step_error("expected a universal goal"));
            };
            let intro = self.proof.apply_intro(rename)?;
            let (name, variable) = intro.bound.ok_or_else(|| {
                self.proof
                    .step_error("the introduced variable has no proof name")
            })?;
            let evidence = intro
                .replay_binder
                .map(ProofStep::IntroBinder)
                .unwrap_or(step);
            Ok((
                self.record_checked_step(evidence, intro.state),
                IntroducedBinder {
                    variable,
                    name,
                    sort: sort.clone(),
                },
            ))
        })
    }

    /// Replay names the universal. The planner has its kernel proposition.
    pub(in crate::surface::proof) fn apply_cited_instance(
        &self,
        source: &CitedPremise,
        argument: &InstanceWitness,
    ) -> Result<(Proof<'a>, Proposition), ClickError> {
        let step = ProofStep::Instantiate {
            quantified: source.spelling.clone(),
            arguments: vec![argument.spelling.clone()],
        };
        self.observe_step_result(step, false, |step| {
            self.ensure_focused_goal(&step)?;
            let (state, conclusion) = self.proof.instantiate_selected(source, argument)?;
            Ok((self.record_checked_step(step, state), conclusion))
        })
    }

    /// The implication and the selected evidence have already been read.
    /// Keep the difference between applying from scope and applying from a
    /// (possibly empty) explicit list. The kernel checks availability here.
    pub(in crate::surface::proof) fn apply_cited_fact(
        &self,
        fact: &CitedPremise,
        selected: Option<&[CitedPremise]>,
    ) -> Result<Proof<'a>, ClickError> {
        let step = match selected {
            Some(premises) => ProofStep::ApplyFactUsing {
                fact: fact.spelling.clone(),
                premises: CitedPremise::spellings(premises),
            },
            None => ProofStep::ApplyFact(fact.spelling.clone()),
        };
        self.observe_step(step, false, |step| {
            let proof = self.proof;
            self.ensure_focused_goal(&step)?;
            let state = proof.check_implication(&fact.kernel, selected)?;
            Ok(self.record_checked_step(step, state))
        })
    }

    /// `deduce` on premises the caller already holds as checked facts. It is
    /// observed and recorded as the written `deduce(...)` of their spellings,
    /// which are not lowered again.
    pub(in crate::surface::proof) fn apply_cited_arithmetic(
        &self,
        premises: &[CitedPremise],
    ) -> Result<Proof<'a>, ClickError> {
        let step = ProofStep::ArithmeticUsing(CitedPremise::spellings(premises));
        self.observe_step(step, false, |step| {
            let driver_proof = self.proof;
            self.ensure_focused_goal(&step)?;
            crate::surface::proof::ProofSearch::apply_cited_arithmetic(driver_proof, premises)
        })
    }

    /// `rewrite` by an equality the caller already holds as a checked fact.
    /// It is observed and recorded as the written `rewrite` of its spelling,
    /// which is not lowered again.
    pub(in crate::surface::proof) fn apply_cited_rewrite(
        &self,
        premise: &CitedPremise,
    ) -> Result<Proof<'a>, ClickError> {
        // A citation can stand for a whole fact. A printed rewrite needs
        // the two operands of the equality in the current proof context.
        let spelling = if self.proof.named_fact(&premise.spelling).is_some() {
            self.proof
                .structural_proposition_candidate(&premise.kernel)
                .ok_or_else(|| {
                    self.proof
                        .step_error("cannot spell the cited equality as a rewrite here")
                })?
        } else {
            premise.spelling.clone()
        };
        let equality =
            crate::surface::proof::surface_synthesis::observed_rewrite_equality(&premise.kernel)
                .unwrap_or_else(|| premise.kernel.clone());
        self.apply_read_rewrite(spelling, Box::new(equality))
    }

    /// A claim can later be proved in a grouped scope. Save the actual
    /// operands of the written instruction, including their direction.
    pub(in crate::surface::proof) fn apply_claim_rewrite(
        &self,
        source: &SyntaxProposition,
    ) -> Result<(Proof<'a>, PreparedRewrite), ClickError> {
        self.observe_step_result(ProofStep::Rewrite(source.clone()), false, |step| {
            self.ensure_focused_goal(&step)?;
            let equality = self.proof.read_rewrite(source)?;
            let proof = self.check_rewrite(step, equality.clone())?;
            Ok((
                proof,
                PreparedRewrite {
                    source: source.clone(),
                    equality,
                },
            ))
        })
    }

    pub(in crate::surface::proof) fn apply_prepared_rewrite(
        &self,
        prepared: &PreparedRewrite,
    ) -> Result<Proof<'a>, ClickError> {
        self.apply_read_rewrite(prepared.source.clone(), prepared.equality.clone())
    }

    fn apply_read_rewrite(
        &self,
        source: SyntaxProposition,
        equality: Box<Proposition>,
    ) -> Result<Proof<'a>, ClickError> {
        self.observe_step(ProofStep::Rewrite(source), false, |step| {
            self.ensure_focused_goal(&step)?;
            self.check_rewrite(step, equality)
        })
    }

    fn check_rewrite(
        &self,
        step: ProofStep,
        equality: Box<Proposition>,
    ) -> Result<Proof<'a>, ClickError> {
        let ProofStep::Rewrite(source) = &step else {
            unreachable!()
        };
        let transition = self.proof.apply_lowered_rewrite(source, equality)?;
        let state = self.proof.publish_checked_transition(transition)?;
        Ok(self.record_checked_step(step, state))
    }

    /// Keep the application as one step. On a returned path each checked
    /// conclusion also carries the pre-application evidence for a later fold.
    pub(in crate::surface::proof) fn apply_cited_planned_theorem(
        &self,
        application: TheoremApplication,
        premises: &[CitedPremise],
    ) -> Result<Proof<'a>, ClickError> {
        let step = ProofStep::ApplyPlannedTheorem {
            application,
            premises: CitedPremise::spellings(premises),
        };
        self.observe_step(step, false, |step| {
            let driver_proof = self.proof;
            self.ensure_focused_goal(&step)?;
            driver_proof
                .driver()
                .apply_planned_theorem_step(step, SelectedPremises::Cited(premises))
        })
    }

    /// Establish a generated claim at this proof site with the ordinary
    /// closer. Return the checked citation even for an already known claim.
    pub(in crate::surface::proof) fn have_by_fact(
        &self,
        claim: CitedPremise,
    ) -> Result<(Proof<'a>, CitedPremise), ClickError> {
        let mut scope = self.open_have_kernel(claim.kernel, claim.spelling)?;
        if !scope.is_complete() {
            scope = scope.driver().apply_step(ProofStep::CloseByFact)?;
        }
        scope.join_cited()
    }

    /// A kernel law can introduce a new argument, such as a shorter
    /// range with a scoped body. Check its arguments and guard at this
    /// point, with search disabled just as in a bare replay.
    pub(in crate::surface::proof) fn check_bare_application(
        &self,
        application: &TheoremApplication,
    ) -> Result<Proof<'a>, ClickError> {
        self.observe_step(
            ProofStep::ApplyTheorem(application.clone()),
            false,
            |step| {
                self.ensure_focused_goal(&step)?;
                self.apply_prepared_theorem(application, false)
            },
        )
    }

    pub(in crate::surface::proof) fn apply_step_without_outcome_wrapping(
        &self,
        step: ProofStep,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        if let ProofStep::ArithmeticUsing(premises) = &step {
            if crate::surface::proof::implicit_solve_scope::checked_only() {
                return Err(driver_proof.step_error("checked-only verification forbids arithmetic search; write its proof steps explicitly"));
            }
            let cited = self.cite_premises(premises, "arithmetic premise")?;
            return crate::surface::proof::ProofSearch::apply_cited_arithmetic(
                driver_proof,
                &cited,
            );
        }
        driver_proof
            .driver()
            .apply_step_without_outcome_wrapping_after_wide(step)
    }

    pub(in crate::surface::proof) fn apply_step_without_outcome_wrapping_after_wide(
        &self,
        step: ProofStep,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        if matches!(
            &step,
            ProofStep::Step
                | ProofStep::StepBind(_)
                | ProofStep::StepContract(_)
                | ProofStep::StepCall(_)
        ) {
            return driver_proof.driver().apply_execution_statement_step(step);
        }
        if matches!(&step, ProofStep::UserTactic(_)) {
            return driver_proof.driver().apply_bare_statement_step(step);
        }

        if let ProofStep::CheckUintn(surfaces) = &step {
            let premises = self.cite_premises(surfaces, "check_uintn premise")?;
            return self.apply_unsigned_comparison(step, &premises);
        }
        // Introduction already chooses the binder. Only an otherwise
        // unnamed binder needs an explicit name in the replay step.
        let mut replay_binder = None;
        let mut introduce = |rename| {
            let intro = driver_proof.apply_intro(rename)?;
            replay_binder = intro.replay_binder;
            Ok(intro.state)
        };
        let checked_proposition_successor = match &step {
            ProofStep::CheckTerminationLocal(function) => Some(
                driver_proof.apply_termination_check(crate::kernel::TerminationCheck::Local(
                    function.clone(),
                )),
            ),
            ProofStep::CheckTerminationComponent { function, strict } => Some(
                driver_proof.apply_termination_check(crate::kernel::TerminationCheck::Component {
                    function: function.clone(),
                    strict: *strict,
                }),
            ),
            ProofStep::CheckTerminationCallbacks => Some(
                driver_proof.apply_termination_check(crate::kernel::TerminationCheck::Callbacks),
            ),
            ProofStep::ApplyFact(fact) | ProofStep::ApplyFactUsing { fact, .. } => {
                let fact = driver_proof.lower_cited_surface_proposition(fact, "`apply` fact")?;
                let selected = match &step {
                    ProofStep::ApplyFactUsing { premises, .. } => {
                        Some(self.cite_premises(premises, "`apply` premise")?)
                    }
                    _ => None,
                };
                Some(driver_proof.check_implication(&fact, selected.as_deref()))
            }
            ProofStep::CloseByFact => Some(driver_proof.apply_close_by_fact()),
            ProofStep::ArithmeticUsing(_) => {
                return Err(driver_proof
                    .step_error("arithmetic search must expand into ordinary proof steps"));
            }

            ProofStep::Intro => Some(introduce(None)),
            ProofStep::IntroAs(name) => Some(introduce(Some(name.into()))),
            ProofStep::IntroBinder(name) => Some(introduce(Some(name.clone()))),
            ProofStep::Enumerate => Some(driver_proof.apply_enumerate()),
            ProofStep::CloseUnreachable => Some(driver_proof.apply_close_unreachable()),
            ProofStep::Instantiate {
                quantified,
                arguments,
            } => Some(driver_proof.apply_fixed_state_instantiate(quantified, arguments)),
            // The parser read each `at(name, ...)` as the point itself.
            ProofStep::PointLet { .. } => Some(Ok(driver_proof.state.clone())),
            _ => None,
        };
        if let Some(successor) = checked_proposition_successor {
            let successor = successor?;
            let evidence_step = replay_binder.map(ProofStep::IntroBinder).unwrap_or(step);
            return Ok(self.record_checked_step(evidence_step, successor));
        }

        if let ProofStep::ApplyPlannedTheorem { premises, .. } = &step {
            let premises = premises.clone();
            return driver_proof
                .driver()
                .apply_planned_theorem_step(step, SelectedPremises::Written(&premises));
        }
        let transition = match &step {
            ProofStep::Induct {
                parameter,
                hypothesis,
            } => driver_proof.apply_induct(parameter, hypothesis),
            ProofStep::ApplyInduction {
                hypothesis,
                arguments,
            } => driver_proof.apply_induction(hypothesis, arguments),
            ProofStep::Reveal(target) => driver_proof.apply_definition(target),
            ProofStep::DestroyResource(resource) => {
                let resolved = driver_proof.resolve_proof_resource_arguments(resource)?;
                driver_proof.apply_lifecycle(&resolved, resource, false)
            }
            ProofStep::UnfoldResource(resource) | ProofStep::UnfoldWitnesses { resource, .. } => {
                let names = match &step {
                    ProofStep::UnfoldWitnesses { names, .. } => names.as_slice(),
                    _ => &[],
                };
                let bound = driver_proof.resolve_proof_resource_arguments(resource)?;
                let mut head = UnfoldHead::written(bound, resource);
                if let Some(transition) =
                    driver_proof.try_unfold_instance_by_arguments(&mut head, names)?
                {
                    Ok(transition)
                } else if driver_proof.focused_outcome_data().is_some() {
                    driver_proof.apply_outcome_resource_unfold(&head, names)
                } else {
                    driver_proof.apply_execution_resource_unfold(head, names)
                }
            }
            ProofStep::ReleaseView(resource) => {
                let resource = driver_proof.resolve_proof_resource_arguments(resource)?;
                driver_proof.apply_release_view(&resource)
            }
            ProofStep::FoldResource(_) | ProofStep::CreateResource(_) => {
                unreachable!("fold was routed through obligation generation")
            }
            ProofStep::ObserveResource(resource) => {
                driver_proof.apply_execution_resource_observation(resource)
            }
            ProofStep::ObserveSubject(resource) => {
                driver_proof.apply_resource_subject_observation(resource)
            }
            ProofStep::Iterated(tactic) => driver_proof.apply_iterated_step(tactic),
            ProofStep::LetSatisfy(binding) => driver_proof.apply_let_satisfy(binding),
            ProofStep::Witness(witness) => driver_proof.apply_fixed_state_witness(witness),
            ProofStep::Rewrite(equality) => {
                let lowered = driver_proof.read_rewrite(equality)?;
                driver_proof.apply_lowered_rewrite(equality, lowered)
            }
            _ => Err(driver_proof
                .step_error("this proof step has not yet migrated to the checked `Proof` API")),
        }?;

        if matches!(step, ProofStep::Witness(_)) {
            return self.finish_witness(step, transition);
        }
        let state = driver_proof.publish_checked_transition(transition)?;
        Ok(self.record_checked_step(step, state))
    }

    fn finish_witness(
        &self,
        step: ProofStep,
        transition: CheckedFocusedTransition,
    ) -> Result<Proof<'a>, ClickError> {
        if self
            .proof
            .goal()
            .is_some_and(crate::surface::proof::proof_object::bounded_existential)
        {
            return self.finish_range_witness(step, transition);
        }
        let state = self.proof.publish_checked_transition(transition)?;
        Ok(self.record_checked_step(step, state))
    }

    /// The instantiated range is bounds AND body. Discharge the first
    /// conjunct as an ordinary have before continuing on the second.
    fn finish_range_witness(
        &self,
        step: ProofStep,
        transition: CheckedFocusedTransition,
    ) -> Result<Proof<'a>, ClickError> {
        let proof = self.proof;
        let Some(Obligation::Proposition(goal)) = transition.branch.as_ref().map(|b| &b.obligation)
        else {
            return Err(proof.step_error("expected a range witness refinement"));
        };
        let Proposition::And(bounds, body) = goal.proposition() else {
            return Err(proof.step_error("expected the range bounds and witness body"));
        };
        // The bounds are spelled as raised from the kernel goal, like any
        // refined goal; a bound that does not raise is a raising defect.
        let written = proof.spelled_goal(bounds).ok_or_else(|| {
            proof.step_error("internal error: the witness range bounds have no Surface spelling")
        })?;
        let proved = if proof.facts().contains(bounds) {
            proof.clone()
        } else {
            self.open_have_kernel(bounds.as_ref().clone(), written.clone())?
                .driver()
                .prove_application_obligation(
                    !super::execution_statements::implicit_solve_disabled(),
                    |_| {
                        proof.step_error(format!(
                            "unproved witness range: `{}`",
                            crate::surface::printing::source_click_proposition(&written)
                        ))
                    },
                )?
        };
        let branch = proved.refined_proposition(
            proved.refined_branch_state(proved.facts().clone()),
            body.as_ref().clone(),
            true,
        );
        let state = proved.publish_checked_transition(CheckedFocusedTransition::replacing(
            proved.state().locals().clone(),
            Some(branch),
            Vec::new(),
            Vec::new(),
        ))?;
        Ok(Proof {
            site: proved.site.clone(),
            context: proved.context.clone(),
            state,
            node: ProofNode::step_child(&proved.node, proved.focused_branch_id(), Arc::new(step)),
        })
    }

    /// Validate the plan's selected premises before recording a bare application.
    /// The recorded step must also be checkable from ambient facts without search.
    fn apply_planned_theorem_step(
        &self,
        step: ProofStep,
        premises: SelectedPremises<'_>,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        let ProofStep::ApplyPlannedTheorem { application, .. } = step else {
            unreachable!("expected a planned theorem application");
        };
        let (checked, requirements) =
            crate::surface::proof::theorem_application::with_bare_replay_requirements(|| {
                driver_proof.check_theorem_with_selected_premises(&application, premises)
            });
        let transition = checked?;
        if !requirements.is_some_and(|requirements| {
            requirements
                .iter()
                .all(|requirement| driver_proof.theorem_requirement_available(requirement))
        }) {
            // Replay can also check obligations with the ordinary fast closer.
            // Validate that path before publishing the selected transition.
            self.apply_prepared_theorem(&application, false)?;
        }
        driver_proof.publish_theorem_application(transition, application)
    }

    pub(in crate::surface::proof) fn apply_step_at(
        &self,
        step: ProofStep,
        source_index: usize,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        driver_proof
            .driver()
            .apply_step_with_origin(step, Some(ProofStepOrigin { source_index }))
    }
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Applies one explicit `Have` through the same owned scope operations as
    /// a source `have` block. Each body step advances the scope's persistent
    /// child `Proof`; joining publishes only the checked proposition and
    /// retains the body's exact surface operations as evidence. A failed
    /// body leaves this immutable root untouched.
    fn apply_named_have_step(
        &self,
        name: Option<String>,
        proposition: &SyntaxProposition,
        proof: &ProofCertificate,
    ) -> Result<Proof<'a>, ClickError> {
        let scope = self
            .proof
            .driver()
            .open_have_as_written(proposition.clone())?
            .name_have(name);
        Self::finish_have_step(scope, proof)
    }

    fn finish_have_step(
        mut scope: ProofScope<'a>,
        proof: &ProofCertificate,
    ) -> Result<Proof<'a>, ClickError> {
        for step in proof.steps() {
            scope = scope.driver().apply_step(step.clone())?;
        }
        scope.join()
    }
}
