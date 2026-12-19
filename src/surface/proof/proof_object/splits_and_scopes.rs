//! Logical/execution/outcome splits, joins, and `have`/`with` scopes.

use super::*;
use crate::kernel::constant_u64;
use crate::kernel::{CompareRelation, MachineIntegerType};

pub(in crate::surface::proof) struct CheckedBothSurfaceChild {
    surface: Option<SyntaxProposition>,
    introductions: Option<crate::kernel::LoweringIntroductions>,
}

impl<'a> Proof<'a> {
    /// The interface certificate already includes the contradiction.
    /// Retire the enclosing goal on that evidence without recording a
    /// second close after the arm's own closer.
    pub(in crate::surface::proof) fn retire_refuted_interface(self) -> Result<Self, ClickError> {
        if self.facts().holds_false() {
            return Ok(self.with_kernel_state(self.apply_close_by_fact()?));
        }
        Ok(self)
    }

    /// Run one resource step on the outcome borrowed by this proposition.
    /// Keep the updated outcome local to the arm for subsequent steps.
    /// The driver requires a refutation before leaving this scope.
    pub(in crate::surface::proof) fn check_return_arm_resource_step(
        &self,
        check: impl FnOnce(Self) -> Result<Self, ClickError>,
    ) -> Result<Self, ClickError> {
        let data = self
            .focused_outcome_data()
            .ok_or_else(|| self.step_error("resource refutation requires a returned outcome"))?;
        let Some(Obligation::Proposition(mut goal)) = self.focused_obligation().cloned() else {
            return Err(self.step_error("expected a proposition in a returned arm"));
        };
        let local = self
            .state
            .replace_focused_obligation(Obligation::FunctionOutcome(OutcomeObligation::new(
                0,
                data.clone(),
            )))
            .map_err(|_| self.step_error("split arm is no longer open"))?;
        let checked = check(self.with_kernel_state(local))?;
        goal.outcome = Some(
            checked
                .focused_outcome_data()
                .ok_or_else(|| checked.step_error("resource step lost its outcome"))?
                .clone(),
        );
        let restored = checked
            .state
            .replace_focused_obligation(Obligation::Proposition(goal))
            .map_err(|_| self.step_error("split arm lost its enclosing goal"))?;
        Ok(checked.with_kernel_state(restored))
    }

    /// The recorded child of a lowering-inserted guard, when the lowering
    /// recorded one for exactly this kernel child: its declared Surface
    /// body and the guard introductions that raise the wrapper.
    fn recorded_guard_surface_child(
        &self,
        target: &Proposition,
        recorded: &BothChildPresentation,
    ) -> Option<CheckedBothSurfaceChild> {
        if !crate::kernel::proof::propositions_are_alpha_equal(&recorded.kernel, target) {
            return None;
        }
        let mut cursor = target;
        for introduction in recorded.introductions.iter() {
            match introduction {
                crate::kernel::LoweringIntroduction::PathFactGuard
                | crate::kernel::LoweringIntroduction::ObligationGuard => {
                    let Proposition::Implies(_, body) = cursor else {
                        return None;
                    };
                    cursor = body;
                }
                // This adapter is specifically for a lowering-inserted
                // wrapper; a written connective raises structurally.
                crate::kernel::LoweringIntroduction::WrittenImplication
                | crate::kernel::LoweringIntroduction::WrittenNegation
                | crate::kernel::LoweringIntroduction::ComparisonNegation
                | crate::kernel::LoweringIntroduction::WrittenUniversal { .. } => return None,
            }
        }
        if std::ptr::eq(cursor, target) {
            return None;
        }
        let candidate = recorded.surface.as_ref()?.clone();
        let lowered = self
            .lower_surface_proposition(&candidate, "`all` recorded guarded body")
            .ok()?;
        if !crate::kernel::proof::propositions_are_alpha_equal(&lowered, cursor) {
            return None;
        }
        Some(CheckedBothSurfaceChild {
            surface: Some(candidate),
            introductions: Some(recorded.introductions.iter().cloned().collect()),
        })
    }

    /// Whether the focused goal is a loop bundle, whose source form, if any,
    /// was synthesized by the closer rather than written.
    fn goal_is_synthesized_bundle(&self) -> bool {
        self.execution_context()
            .is_some_and(|context| context.constants.invariant_body_context.is_some())
    }

    /// The Surface spellings of the two children of a checked `both` split,
    /// raised from the kernel children (`docs/internals/raise-lower-principle.md`):
    /// a lowering-recorded guard child, else a loop bundle member's
    /// synthesized form, a recorded fact that states the child, or its
    /// structural raising. A conjunction member of a loop bundle stays
    /// unspelled: it is split again, and spelling it here would synthesize
    /// the rest of the bundle once per member. A child no route spells keeps
    /// its kernel goal.
    ///
    /// This is output-sized: two kernel children, each raised once.
    pub(in crate::surface::proof) fn checked_both_surface_children(
        &self,
    ) -> [CheckedBothSurfaceChild; 2] {
        let unspelled = || CheckedBothSurfaceChild {
            surface: None,
            introductions: None,
        };
        let goal = self.goal();
        let sequence = goal.and_then(crate::kernel::retained_sequence_equality_view);
        let Some(Proposition::And(left, right)) = sequence.as_ref().or(goal) else {
            return [unspelled(), unspelled()];
        };
        let records = self
            .proposition_obligation()
            .and_then(|goal| goal.presentation.both_children.as_deref());
        let is_bundle = self.goal_is_synthesized_bundle();
        let child = |index: usize, kernel: &Proposition| {
            if let Some(recorded) = records
                .and_then(|records| self.recorded_guard_surface_child(kernel, &records[index]))
            {
                return recorded;
            }
            if matches!(kernel, Proposition::And(..)) && is_bundle {
                return unspelled();
            }
            CheckedBothSurfaceChild {
                surface: (is_bundle && !matches!(kernel, Proposition::And(..)))
                    .then(|| self.synthesized_bundle_member_surface(kernel))
                    .flatten()
                    .or_else(|| self.spelled_goal(kernel))
                    .or_else(|| self.conjunct_goal_spelling(kernel)),
                introductions: None,
            }
        };
        [child(0, left), child(1, right)]
    }

    pub(in crate::surface::proof) fn has_conjunctive_goal(&self) -> bool {
        self.goal().is_some_and(|goal| {
            matches!(goal, Proposition::And(..))
                || matches!(
                    crate::kernel::retained_sequence_equality_view(goal),
                    Some(Proposition::And(..))
                )
        })
    }

    pub(in crate::surface::proof) fn split_focused_both(
        &self,
    ) -> Result<(Self, SplitId, [BranchId; 2]), ClickError> {
        let surface_children = self.checked_both_surface_children();
        let (state, split, ids) = self
            .state
            .split_proposition_both(|parent, left| {
                let mut child = parent.clone();
                let selected = &surface_children[usize::from(!left)];
                child.surface = selected.surface.clone().map(Arc::new);
                child.introductions = selected
                    .introductions
                    .clone()
                    .map_or_else(GoalIntroductions::default, GoalIntroductions::recorded);
                child.both_children = None;
                child
            })
            .map_err(|message| self.step_error(message))?
            .into_parts();
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::marker(&self.node, self.focused_branch_id(), ids.to_vec()),
        };
        successor.record_trace_split(
            &successor.node,
            ids,
            &[Vec::new(), Vec::new()],
            "all",
            ["left", "right"],
        );
        Ok((successor, split, ids))
    }

    pub(in crate::surface::proof) fn conjunction_checkpoint(
        &self,
        ids: [BranchId; 2],
    ) -> Result<ProofCheckpoint<'a>, ClickError> {
        let mut marker = self.checkpoint();
        for (slot, id) in marker.conjuncts.iter_mut().zip(ids) {
            let focused = self.focus_branch(id)?;
            // The expanded `both` labels each arm with its goal raised from
            // the kernel conjunct; the author's text of that half is kept
            // for messages only.
            if let Some(kernel) = focused.goal() {
                if matches!(kernel, Proposition::And(..)) {
                    // Raise this subtree only if its certificate keeps the
                    // whole child as one arm. Flat certificates name leaves.
                    marker
                        .unspelled_conjuncts
                        .get_or_insert_with(|| Arc::new(self.clone()));
                } else {
                    *slot = focused.conjunct_goal_spelling(kernel).map(Arc::new);
                }
            }
        }
        Ok(marker)
    }

    pub(in crate::surface::proof) fn join_focused_both(
        &self,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
    ) -> Result<Self, ClickError> {
        self.join_focused_branch(marker, split, ids, |left, right| {
            let mut conjuncts = marker.conjuncts.clone();
            if let Some(origin) = &marker.unspelled_conjuncts {
                for ((label, proof), id) in conjuncts.iter_mut().zip([&left, &right]).zip(ids) {
                    if label.is_none()
                        && !matches!(proof.steps(), [ProofStep::Both { .. }])
                        && let Ok(focused) = origin.focus_branch(id)
                        && let Some(goal @ Proposition::And(..)) = focused.goal()
                    {
                        *label = focused.conjunct_goal_spelling(goal).map(Arc::new);
                    }
                }
            }
            ProofStep::Both {
                conjuncts,
                left_proof: Box::new(left),
                right_proof: Box::new(right),
            }
        })
    }

    /// Splits the focused branch proposition goal into two labeled sibling case
    /// goals inside this same proof state.
    ///
    /// This is the in-`Proof` form of `cases`: the parent obligation's id is
    /// retired by the split, each arm owns the same claim under its exact
    /// disjunct in its own path-local context, and both siblings coexist in
    /// one goal collection — arms are proven by focusing each recorded id in
    /// turn on one lineage. The split marker node records this split
    /// instance; the join accepts only derivations that pass through it.
    pub(in crate::surface::proof) fn split_focused_cases(
        &self,
        disjunction: SyntaxProposition,
    ) -> Result<(Self, SplitId, [BranchId; 2]), ClickError> {
        let kernel = self.lower_surface_proposition(&disjunction, "`cases` disjunction")?;
        // The trace shows the disjunct each arm assumes.
        let traced_arms = crate::surface::proof_trace::enabled_for(self.claim_label()).then(|| {
            let view = crate::kernel::sequence_membership_view(&kernel);
            match view.as_ref().unwrap_or(&kernel) {
                Proposition::Or(left, right) => {
                    [vec![left.as_ref().clone()], vec![right.as_ref().clone()]]
                }
                _ => [Vec::new(), Vec::new()],
            }
        });
        let (state, split, ids) = self
            .state
            .split_proposition_cases(kernel)
            .map_err(|error| match error {
                PropositionSplitError::Completed => {
                    self.step_error("`cases` follows a completed proof")
                }
                PropositionSplitError::NotProposition => {
                    self.step_error("`cases` requires a proposition goal")
                }
                PropositionSplitError::MissingDisjunction => self.step_error(format!(
                    "`cases` requires its exact disjunction as an available fact: `{}`",
                    crate::surface::diagnostics::describe_click_proposition(&disjunction)
                )),
                PropositionSplitError::ExpectedDisjunction => self.step_error(format!(
                    "`cases` requires a disjunction, got `{}`",
                    crate::surface::diagnostics::describe_click_proposition(&disjunction)
                )),
                PropositionSplitError::NonComplementaryCases => {
                    unreachable!("cases does not supply complementary branch facts")
                }
            })?
            .into_parts();
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            // The marker records the split instance in the lineage; its
            // identity is what the join verifies (identity rule 3).
            node: ProofNode::marker(&self.node, self.focused_branch_id(), ids.to_vec()),
        };
        if let Some(facts) = traced_arms {
            successor.record_trace_split(&successor.node, ids, &facts, "cases", ["left", "right"]);
        }
        Ok((successor, split, ids))
    }

    /// Splits the focused branch proposition goal under a condition and its exact
    /// surface negation inside this same proof state: the in-`Proof` form of
    /// proof `if`. Unlike `cases`, the condition need not be an available
    /// fact beforehand.
    pub(in crate::surface::proof) fn split_focused_if(
        &self,
        condition: SyntaxProposition,
    ) -> Result<(Self, SplitId, [BranchId; 2]), ClickError> {
        let then_fact = self.lower_surface_proposition(&condition, "proof `if` condition")?;
        let else_surface = SyntaxProposition::Not(Box::new(condition.clone()));
        let else_fact = self.lower_surface_proposition(&else_surface, "proof `if` negation")?;
        self.split_focused_if_facts(then_fact, else_fact)
    }

    /// Splits the focused proposition goal on a kernel condition the closer
    /// built: the arms take the condition and its kernel negation. Nothing
    /// is lowered; the written condition reaches the certificate only when
    /// the split joins.
    pub(in crate::surface::proof) fn split_focused_if_kernel(
        &self,
        then_fact: Proposition,
    ) -> Result<(Self, SplitId, [BranchId; 2]), ClickError> {
        let Proposition::ConditionIs(condition, polarity) = &then_fact else {
            return Err(self.step_error("proof `if` requires a condition"));
        };
        let else_fact = Proposition::condition_is(condition.clone(), !*polarity);
        self.split_focused_if_facts(then_fact, else_fact)
    }

    fn split_focused_if_facts(
        &self,
        then_fact: Proposition,
        else_fact: Proposition,
    ) -> Result<(Self, SplitId, [BranchId; 2]), ClickError> {
        let traced_arms = crate::surface::proof_trace::enabled_for(self.claim_label())
            .then(|| [vec![then_fact.clone()], vec![else_fact.clone()]]);
        let (state, split, ids) = self
            .state
            .split_proposition_if(then_fact, else_fact)
            .map_err(|error| match error {
                PropositionSplitError::Completed => {
                    self.step_error("`if` follows a completed proof")
                }
                PropositionSplitError::NotProposition => {
                    self.step_error("proof `if` requires a proposition goal")
                }
                PropositionSplitError::NonComplementaryCases => self.step_error(
                    "proof `if` condition and negation did not lower to complementary facts",
                ),
                PropositionSplitError::MissingDisjunction
                | PropositionSplitError::ExpectedDisjunction => {
                    unreachable!("proof if does not require a disjunction")
                }
            })?
            .into_parts();
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::marker(&self.node, self.focused_branch_id(), ids.to_vec()),
        };
        if let Some(facts) = traced_arms {
            successor.record_trace_split(&successor.node, ids, &facts, "if", ["then", "else"]);
        }
        Ok((successor, split, ids))
    }

    /// Splits one retained execution frontier under an exhaustive proof-level
    /// condition. Both arms share the already-checked C state and receive only
    /// their respective logical polarity; subsequent statement steps remain
    /// independently checked on each sibling.
    pub(in crate::surface::proof) fn split_focused_execution_if(
        &self,
        condition: SyntaxProposition,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        self.split_focused_execution_if_with_surface_condition(condition.clone(), condition)
    }

    /// The source-successor adapter has already checked that its written
    /// condition names the current C branch. Keep that checked logical case
    /// and its frozen C spelling separate, and retain the spelling before
    /// either arm executes instead of changing it after history is recorded.
    fn split_focused_execution_if_with_surface_condition(
        &self,
        condition: SyntaxProposition,
        surface_condition: SyntaxProposition,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        let else_surface = SyntaxProposition::Not(Box::new(condition.clone()));
        self.split_focused_execution_case_partition(
            [condition.clone(), else_surface],
            None,
            ProofCaseCondition::If(surface_condition),
            "proof `if`",
            None,
        )
    }

    /// Splits one retained execution frontier under `cases`: the arms take
    /// the two sides of the written disjunction, which must be an exact
    /// available fact. For more than two arms the left side is itself the
    /// disjunction of the earlier arms, split again inside the left arm.
    pub(in crate::surface::proof) fn split_focused_execution_disjunction(
        &self,
        disjunction: SyntaxProposition,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        self.split_execution_disjunction(disjunction, None)
    }

    pub(in crate::surface::proof) fn split_preservation_disjunction(
        &self,
        disjunction: SyntaxProposition,
        source_index: usize,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        self.split_execution_disjunction(disjunction, Some(source_index))
    }

    fn split_execution_disjunction(
        &self,
        disjunction: SyntaxProposition,
        preservation_site: Option<usize>,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        let SyntaxProposition::Or(left, right) = &disjunction else {
            return Err(self.step_error(format!(
                "`cases` requires a disjunction, got `{}`",
                crate::surface::diagnostics::describe_click_proposition(&disjunction)
            )));
        };
        // The arms take the two sides of the disjunction as it lowered, so
        // they are exactly the sides of the available fact.
        let lowered = self.lower_surface_proposition(&disjunction, "`cases` disjunction")?;
        let Proposition::Or(left_fact, right_fact) = lowered else {
            return Err(self.step_error(format!(
                "`cases` disjunction `{}` did not lower to a disjunction",
                crate::surface::diagnostics::describe_click_proposition(&disjunction)
            )));
        };
        let arms = [left.as_ref().clone(), right.as_ref().clone()];
        self.split_focused_execution_case_partition(
            arms,
            Some([*left_fact, *right_fact]),
            ProofCaseCondition::Cases(disjunction),
            "`cases`",
            preservation_site,
        )
    }

    /// The shared split: each arm receives exactly its own case fact. For a
    /// proof `if` the facts are complementary; for `cases` the kernel
    /// requires their disjunction as an available fact.
    fn split_focused_execution_case_partition(
        &self,
        arm_surfaces: [SyntaxProposition; 2],
        arm_facts: Option<[Proposition; 2]>,
        case_condition: ProofCaseCondition,
        tactic: &str,
        preservation_site: Option<usize>,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        let branch_state = &self.focused_branch().expect("focused branch exists").state;
        let parent_execution = branch_state
            .execution
            .clone()
            .expect("an execution frontier owns its checked state");
        let [then_surface, else_surface] = arm_surfaces;
        let [then_fact, else_fact] = match arm_facts {
            Some(facts) => facts,
            None => [
                self.lower_surface_proposition(&then_surface, &format!("{tactic} case"))?,
                self.lower_surface_proposition(&else_surface, &format!("{tactic} case"))?,
            ],
        };
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("an execution frontier has an execution context")
        };
        let route = new_terminal_execution_route()?;
        let arm_presentation =
            |surface_fact: SyntaxProposition, fact: &Proposition, value: bool| {
                let mut presentation = parent_execution.presentation.clone();
                presentation
                    .surface_propositions
                    .record_lowering(&surface_fact, fact)?;
                // An `if` records the polarity of its condition; each `cases`
                // arm records that its own disjunct holds, which stays true
                // where the disjuncts overlap.
                let (case_surface, case_value) = match &case_condition {
                    ProofCaseCondition::If(condition) => (condition.clone(), value),
                    ProofCaseCondition::Cases(_) => (surface_fact.clone(), true),
                };
                let disjunction_arm = match &case_condition {
                    ProofCaseCondition::Cases(disjunction) => {
                        Some(Arc::new((disjunction.clone(), value)))
                    }
                    ProofCaseCondition::If(_) => None,
                };
                presentation.case_assumptions.push(CaseAssumption {
                    loop_guard: None,
                    disjunction_arm: disjunction_arm.clone(),
                    tactic_index: context.tactic_index,
                    condition: match &case_condition {
                        ProofCaseCondition::If(_) => then_surface.clone(),
                        ProofCaseCondition::Cases(_) => surface_fact.clone(),
                    },
                    value: match &case_condition {
                        ProofCaseCondition::If(_) => value,
                        ProofCaseCondition::Cases(_) => true,
                    },
                    fact: Some(fact.clone()),
                    match_arm: None,
                });
                // Record this checked case before its body opens nested cases.
                // Returned paths then share the already ordered prefix instead
                // of rebuilding every nested decision at each terminal join.
                presentation.branch_decisions.push(ExecutionBranchDecision {
                    disjunction_arm,
                    fingerprint: std::sync::OnceLock::from(ExecutionBranchDecisions::key(
                        &case_surface,
                    )),
                    condition: case_surface,
                    value: case_value,
                });
                presentation.branch_decisions.record_route(route, value);
                if let Some(occurrence) = preservation_site
                    && presentation.surface_record.blocker.is_none()
                    && let ProofCaseCondition::Cases(disjunction) = &case_condition
                {
                    presentation
                        .surface_record
                        .path_choices
                        .push(SurfacePathChoice {
                            occurrence,
                            selector: SurfacePathSelector::Disjunction(disjunction.clone(), None),
                            value,
                            tactic_offset: self.path_step_count()?,
                            scope_end: None,
                        });
                }
                Ok(presentation)
            };
        let presentations = [
            arm_presentation(then_surface.clone(), &then_fact, true)?,
            arm_presentation(else_surface, &else_fact, false)?,
        ];
        self.split_presented_cases(
            then_surface,
            [then_fact, else_fact],
            presentations,
            case_condition,
            tactic,
            route,
        )
    }

    pub(super) fn split_presented_cases(
        &self,
        then_surface: SyntaxProposition,
        [then_fact, else_fact]: [Proposition; 2],
        presentations: [ExecutionProofPresentation; 2],
        case_condition: ProofCaseCondition,
        tactic: &str,
        route: usize,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        let branch_state = &self.focused_branch().expect("focused branch exists").state;
        let parent_execution = branch_state
            .execution
            .as_ref()
            .expect("an execution frontier owns its checked state");
        let (state, split, ids, path_facts) = self
            .state
            .split_frontier_if(then_fact, else_fact, presentations)
            .map_err(|error| match error {
                FrontierSplitError::Completed => {
                    self.step_error(format!("{tactic} follows a completed proof"))
                }
                FrontierSplitError::NotFrontier => self.step_error(format!(
                    "{tactic} cannot advance C execution inside a proposition proof"
                )),
                FrontierSplitError::MissingExecution => {
                    self.step_error("execution-frontier proof lost its semantic state")
                }
                FrontierSplitError::NonComplementaryCases => match &case_condition {
                    ProofCaseCondition::If(_) => self.step_error(
                        "proof `if` condition and negation did not lower to complementary facts",
                    ),
                    ProofCaseCondition::Cases(disjunction) => self.step_error(format!(
                        "`cases` requires its exact disjunction as an available fact: `{}`",
                        crate::surface::diagnostics::describe_click_proposition(disjunction)
                    )),
                },
            })?
            .into_parts_with_facts();
        let then_branch = state
            .open_branches()
            .get(ids[0])
            .expect("the kernel returned its open then branch");
        let else_branch = state
            .open_branches()
            .get(ids[1])
            .expect("the kernel returned its open else branch");
        let then_facts = then_branch.state.facts.clone();
        let else_facts = else_branch.state.facts.clone();
        let then_execution = then_branch
            .state
            .execution
            .clone()
            .expect("a kernel frontier split retains then execution");
        let else_execution = else_branch
            .state
            .execution
            .clone()
            .expect("a kernel frontier split retains else execution");
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::marker(&self.node, self.focused_branch_id(), ids.to_vec()),
        };
        successor.record_trace_branch(&successor.node, ids, &path_facts, &then_surface);
        let record = Box::new(ExecutionProofCaseSplitData {
            marker: successor.checkpoint(),
            route,
            split,
            arm_branches: ids,
            case_condition,
            base_facts: [then_facts, else_facts],
            base_executions: [then_execution, else_execution],
            path_facts,
            common_facts: branch_state.facts.clone(),
            parent_locals: self.state.locals().clone(),
            parent_execution: parent_execution.clone(),
            execution_start_state: parent_execution
                .core
                .frontier
                .execution_start_state(&parent_execution.core.state)
                .clone(),
        });
        Ok((successor, record))
    }

    /// Joins a completed in-`Proof` `if` split with one structured `If`
    /// step, under the same rules as [`Self::join_focused_cases`].
    pub(in crate::surface::proof) fn join_focused_if(
        &self,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
        condition: SyntaxProposition,
    ) -> Result<Self, ClickError> {
        self.join_focused_branch(marker, split, ids, |left, right| ProofStep::If {
            condition,
            ensuring: None,
            then_proof: Box::new(left),
            else_proof: Box::new(right),
        })
    }

    pub(in crate::surface::proof) fn retain_proposition_arm_finish(&self) -> Self {
        Self {
            node: ProofNode::step_child(
                &self.node,
                self.focused_branch_id(),
                Arc::new(ProofStep::Finish),
            ),
            ..self.clone()
        }
    }

    pub(in crate::surface::proof) fn join_proposition_branch(
        &self,
        root: &Self,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
        common: impl IntoIterator<Item = (Proposition, SyntaxProposition)>,
        step: impl FnOnce(ProofCertificate, ProofCertificate) -> ProofStep,
    ) -> Result<Self, ClickError> {
        let common = common
            .into_iter()
            .filter(|(fact, surface)| root.join_fact_in_scope(fact, surface))
            .collect::<Vec<_>>();
        let state = self
            .state
            .join_proposition_split(
                &root.state,
                split,
                ids,
                common.iter().map(|(fact, _)| fact.clone()).collect(),
            )
            .map_err(|message| root.step_error(message))?;
        let mut locals = state.locals().clone();
        locals.next_choice_variable = locals
            .next_choice_variable
            .max(self.state.locals().next_choice_variable);
        let mut joined =
            self.retain_focused_branch_join(state.with_locals(locals), marker, split, ids, step)?;
        for (fact, surface) in common {
            joined = joined.with_local_surface_fact(&surface, &fact)?;
        }
        Ok(joined)
    }

    pub(super) fn join_fact_in_scope(
        &self,
        fact: &Proposition,
        surface: &SyntaxProposition,
    ) -> bool {
        !self.facts().contains_top_level(fact)
            && !fact.is_kernel_authority()
            && self
                .lower_proposition_spelling(surface)
                .is_ok_and(|lowered| {
                    crate::kernel::proof::propositions_are_alpha_equal(&lowered, fact)
                })
    }

    /// Joins a completed in-`Proof` case split: both recorded sibling goals
    /// must be discharged, the derivation must pass through the split's
    /// exact marker, and the retained certificate embeds each arm's steps
    /// partitioned by the per-step goal attribution recorded when they were
    /// applied — never inferred from final states.
    pub(in crate::surface::proof) fn join_focused_cases(
        &self,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
        disjunction: SyntaxProposition,
    ) -> Result<Self, ClickError> {
        self.join_focused_branch(marker, split, ids, |left, right| ProofStep::Cases {
            disjunction,
            ensuring: None,
            left_proof: Box::new(left),
            right_proof: Box::new(right),
        })
    }

    /// Splits the steps recorded since `marker` into per-arm certificates by
    /// the goal attribution stamped on each node when it was applied. The
    /// derivation must pass through the split's exact marker (foreign splits
    /// of the same root collide numerically but fail pointer identity), and
    /// every step in the region must be attributed to one of the two
    /// recorded arms.
    pub(super) fn partition_steps_since(
        &self,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
    ) -> Result<[Vec<ProofStep>; 2], ClickError> {
        let mut left_steps = Vec::new();
        let mut right_steps = Vec::new();
        let mut node = Some(self.node.clone());
        loop {
            let Some(current) = node else {
                return Err(self.step_error(format!(
                    "cannot join: the derivation did not pass through split {split:?}"
                )));
            };
            if Arc::ptr_eq(&current, &marker.node) {
                break;
            }
            if let Some(step) = &current.step {
                if current.focused_branch == ids[0] {
                    left_steps.push(step.as_ref().clone());
                } else if current.focused_branch == ids[1] {
                    right_steps.push(step.as_ref().clone());
                } else {
                    return Err(self.step_error(format!(
                        "cannot join: a step was attributed outside split {split:?}"
                    )));
                }
            }
            node = current.parent.clone();
        }
        left_steps.reverse();
        right_steps.reverse();
        Ok([left_steps, right_steps])
    }

    pub(super) fn join_focused_branch(
        &self,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
        step: impl FnOnce(ProofCertificate, ProofCertificate) -> ProofStep,
    ) -> Result<Self, ClickError> {
        let state = self
            .state
            .join_closed_split(split, ids, marker.node.focused_branch)
            .map_err(|error| match error {
                ProofJoinError::ArmIncomplete(arm) => {
                    let name = ["left", "right"][arm];
                    self.step_error(format!("cannot join `cases`: {name} arm is incomplete"))
                }
                ProofJoinError::InvalidSplit => {
                    self.step_error(format!("cannot join: invalid split identity {split:?}"))
                }
            })?;
        self.retain_focused_branch_join(state, marker, split, ids, step)
    }

    fn retain_focused_branch_join(
        &self,
        state: KernelProofHandle,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
        step: impl FnOnce(ProofCertificate, ProofCertificate) -> ProofStep,
    ) -> Result<Self, ClickError> {
        let [left_steps, right_steps] = self.partition_steps_since(marker, split, ids)?;
        let parent = marker.node.parent.clone().ok_or_else(|| {
            self.step_error("cannot join `cases`: the split marker lost its root")
        })?;
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::step_child(
                &parent,
                marker.node.focused_branch,
                Arc::new(step(
                    ProofCertificate::from_steps(left_steps)?,
                    ProofCertificate::from_steps(right_steps)?,
                )),
            ),
        };
        if crate::surface::proof_trace::enabled_for(self.claim_label()) {
            let added = successor.state().added_facts();
            crate::surface::proof_trace::record_join(
                crate::surface::proof_trace::trace_node_key(&successor.node),
                crate::surface::proof_trace::TraceJoin {
                    marker: Arc::as_ptr(&marker.node) as usize,
                    arms: [
                        trace_arm_lineage(&self.node, &marker.node, ids[0]),
                        trace_arm_lineage(&self.node, &marker.node, ids[1]),
                    ],
                    facts: added
                        .iter()
                        .filter(|fact| crate::surface::proof_trace::visible_checked_fact(fact))
                        .take(8)
                        .cloned()
                        .map(|fact| successor.checked_trace_fact(fact))
                        .collect(),
                    more_facts: added
                        .iter()
                        .filter(|fact| crate::surface::proof_trace::visible_checked_fact(fact))
                        .count()
                        .saturating_sub(8),
                    continuation_arm: None,
                    arm_paths: None,
                    _retained: Box::new(self.node.clone()),
                },
            );
        }
        Ok(successor)
    }

    /// Selects the exact entry goal produced for one loop invariant. Known
    /// leading antecedents are consumed by exact lookup; all other connectives
    /// remain for the written body. The scope shares its phase's persistent
    /// facts and publishes only the goal its completed body actually proved.
    pub(in crate::surface::proof) fn begin_loop_entry_goal(
        &self,
        proposition: SyntaxProposition,
        obligation: &crate::kernel::ProofObligation,
    ) -> Result<ProofScope<'a>, ClickError> {
        let mut kernel = obligation.proposition();
        let mut stripped = 0;
        while let Proposition::Implies(antecedent, body) = kernel {
            if !self.facts().contains(antecedent) {
                break;
            }
            kernel = body;
            stripped += 1;
        }
        let introductions = obligation
            .introductions()
            .map(|record| record.get(stripped..).unwrap_or_default().to_vec());
        let mut body_surface = proposition.clone();
        // A range declaration also owes its native span bound. That goal
        // is the count comparison, not the loadability predicate; retaining
        // a theorem application must use a source spelling of the judgment
        // it actually checked. Build it from this declaration's endpoints
        // and validate it against the producer's exact obligation.
        if let SyntaxProposition::Loadable { segment } = &body_surface
            && let Some((_, start, end)) = segment.surface_range()
            && let Some((MachineIntegerType::UInt64, CompareRelation::LessEqual, [_, limit], true)) =
                kernel.machine_comparison_operands()
            && let Some((crate::kernel::MachineIntegerType::UInt64, limit)) =
                limit.written_literal_bits()
        {
            // A zero-based span is stored as its end. Its spelling must
            // name that term, rather than introduce a new subtraction node.
            let starts_at_zero = matches!(
                start,
                SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) if matches!(value.value().written_machine(), Some((format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64 | MachineIntegerType::UInt64), word)) if matches!(word.written_input_view().written_leaf(), Some(crate::kernel::WrittenMachineLeaf::Literal(written,0)) if format == written))
            ) || matches!(start, SyntaxTerm::IntegerLiteral(value) if value == "0");
            let candidate = SyntaxProposition::Comparison {
                left: if starts_at_zero {
                    end.clone()
                } else {
                    SyntaxTerm::Subtract(Box::new(end.clone()), Box::new(start.clone()))
                },
                operator: ComparisonOperator::LessEqual,
                right: SyntaxTerm::ProgramExpression(
                    crate::kernel::program_expression::uint64_literal(constant_u64(limit)),
                ),
            };
            if self
                .lower_surface_proposition(&candidate, "loop span bound")
                .is_ok_and(|lowered| {
                    crate::kernel::proof::propositions_are_alpha_equal(&lowered, kernel)
                })
            {
                // Keep the machine span's Integer observation explicit when
                // a retained application prints this goal as a nested `have`.
                body_surface = crate::surface::proof::smart_closures::observed_native_arithmetic(
                    kernel, &candidate,
                );
            }
        }
        let body = self.focus_fixed_state_goal_with_surface(kernel.clone(), Some(body_surface))?;
        let scope = ProofScope {
            root: self.clone(),
            structure: Box::new(ProofScopeStructure::Have {
                name: None,
                proposition,
                kernel: kernel.clone(),
            }),
            body,
            introduced_facts: Vec::new(),
            loop_entry_goal: Some((Arc::new(obligation.clone()), stripped)),
        };
        scope.with_reported_goal_introductions(kernel, introductions)
    }

    /// Open a nested proposition scope, reporting unmet lowering requirements
    /// through the ordinary obligation channel. This operation never schedules
    /// their proofs; the driver handles them at the original frontier.
    pub(in crate::surface::proof) fn begin_have(
        &self,
        proposition: SyntaxProposition,
        observed_spelling: bool,
    ) -> Result<ProofScope<'a>, ClickError> {
        #[cfg(test)]
        let _fast_operation = crate::kernel::search::FastOperationScope::enter("begin_have");
        #[cfg(test)]
        CHECKED_HAVE_OPERATIONS.with(|count| count.set(count.get() + 1));
        if self.state().open_branches().is_discharged() {
            return Err(self.step_error("`have` follows a completed proof"));
        }
        match (self.focused_obligation(), self.context.as_ref()) {
            (Some(Obligation::Proposition(_) | Obligation::FunctionOutcome(_)), _) => {}
            (
                Some(Obligation::Frontier(_)),
                ProofContext::FixedState(_) | ProofContext::Execution(_),
            ) => {}
            _ => {
                return Err(
                    self.step_error("`have` requires a proposition or fixed-state proof context")
                );
            }
        }
        let (kernel, kernel_introductions) =
            self.lower_surface_goal_recording_introductions(&proposition, "`have` proposition")?;
        let proposition = if observed_spelling {
            crate::surface::proof::smart_closures::observed_native_arithmetic(&kernel, &proposition)
        } else {
            proposition
        };
        self.begin_have_of(proposition, kernel, kernel_introductions)
    }

    /// Open a generated `have` whose kernel proposition the closer built.
    /// The kernel proposition is the scope's interface; `spelling` is only
    /// its presentation, written by expansion, and is not lowered here.
    pub(in crate::surface::proof) fn begin_have_kernel(
        &self,
        kernel: Proposition,
        spelling: SyntaxProposition,
    ) -> Result<ProofScope<'a>, ClickError> {
        #[cfg(test)]
        let _fast_operation = crate::kernel::search::FastOperationScope::enter("begin_have");
        if self.state().open_branches().is_discharged() {
            return Err(self.step_error("`have` follows a completed proof"));
        }
        match (self.focused_obligation(), self.context.as_ref()) {
            (Some(Obligation::Proposition(_) | Obligation::FunctionOutcome(_)), _) => {}
            (
                Some(Obligation::Frontier(_)),
                ProofContext::FixedState(_) | ProofContext::Execution(_),
            ) => {}
            _ => {
                return Err(
                    self.step_error("`have` requires a proposition or fixed-state proof context")
                );
            }
        }
        let spelling =
            crate::surface::proof::smart_closures::observed_native_arithmetic(&kernel, &spelling);
        // Expansion prints this generated universal as a range. Record
        // its binder here, before raising can turn it into a plain forall.
        // Both the generated certificate and its replay then scope the
        // membership implication under the same introduction.
        let range = match (&kernel, &spelling) {
            (
                Proposition::ForAll {
                    var, sort, body, ..
                },
                SyntaxProposition::RangeAll { item, .. },
            ) if matches!(body.as_ref(), Proposition::Implies(..)) => {
                Some(crate::kernel::LoweringIntroduction::WrittenUniversal {
                    name: item.kernel_name(),
                    variable: **var,
                    pointer: false,
                    integer: matches!(sort, crate::kernel::Sort::Integer),
                    range: true,
                })
            }
            _ => None,
        };
        let mut scope = self.begin_have_of(spelling, kernel, None)?;
        if let Some(binder) = range {
            scope.body = scope
                .body
                .with_recorded_goal_introductions(Some(vec![binder]));
        }
        Ok(scope)
    }

    fn begin_have_of(
        &self,
        proposition: SyntaxProposition,
        kernel: Proposition,
        kernel_introductions: Option<crate::kernel::LoweringIntroductions>,
    ) -> Result<ProofScope<'a>, ClickError> {
        let (body_kernel, body_introductions) = (kernel.clone(), kernel_introductions);
        // Opening a frontier goal must not reconstruct an ambient composition
        // context. Its written proof establishes separation from selected
        // evidence; the direct held-resource observation below is independent.
        let at_frontier = matches!(self.focused_obligation(), Some(Obligation::Frontier(_)));
        let resource_unfolded = self
            .execution()
            .is_some_and(|execution| execution.presentation.resource_unfolded);
        // The current partition can answer a selected owned-field query
        // directly. Try it before general reasoning over older compositions:
        // those may require expensive state/range transport even though
        // both current owners already establish this goal.
        let held_facts = if let Some(execution) = self.execution() {
            self.facts()
                .with_selected_held_resource_separation(&body_kernel, &execution.core.state)
        } else {
            self.facts().clone()
        };
        let body_facts = if !at_frontier || resource_unfolded {
            held_facts.with_selected_resource_separation(&body_kernel)
        } else {
            held_facts
        };
        let body_execution = self.branch_execution().cloned();
        // Outcome certification must see the assumptions that preceded this
        // scope, not the facts its checked premise-selection operations just
        // derived. Keep those selected facts in the successor below.
        let retain_outcome_root = self.focused_outcome_data().is_some();
        let body_context = BranchState {
            facts: if retain_outcome_root {
                self.facts().clone()
            } else {
                body_facts.clone()
            },
            execution: body_execution,
        };
        // An execution `have` borrows the current immutable frontier solely
        // as its proposition-lowering/theorem context, shared by identity on
        // the nested goal; a `have` stated at a function outcome borrows that
        // outcome's result-aware outcome proof data the same way. The nested goal
        // cannot publish a changed frontier or outcome: `join` restores the
        // exact root state. The named proposition is the scope
        // interface, independently of the steps used inside its body.

        let mut body_goal = match self.focused_outcome_data() {
            Some(outcome_data) => OpenBranch::surface_proposition_at_outcome(
                body_context,
                outcome_data.clone(),
                body_kernel.clone(),
                proposition.clone(),
            ),
            None => OpenBranch::surface_proposition_in(
                body_context,
                body_kernel.clone(),
                proposition.clone(),
            ),
        };
        if let Obligation::Proposition(body) = &mut body_goal.obligation
            && let Some(Obligation::Proposition(parent)) = self.focused_obligation()
        {
            body.surface_bindings = parent.surface_bindings.clone();
            body.introduced_antecedents = parent.introduced_antecedents;
        }
        let selected_obligation = retain_outcome_root.then(|| body_goal.obligation.clone());
        let body_state = KernelProofObject::root(self.state().locals().clone(), body_goal);
        let body_state = if let Some(scope) = self.termination_scope() {
            body_state.with_termination_context(scope.clone())
        } else {
            body_state
        };
        let body_state = if let Some(obligation) = selected_obligation {
            body_state
                .replace_focused_obligation_and_facts(obligation, body_facts)
                .map_err(|_| self.step_error("selected have facts lost their proposition scope"))?
        } else {
            body_state
        };
        let body = Proof {
            site: self.site.nested(ProofStepBlock::Have),
            context: self.context.clone(),
            state: body_state,
            node: Arc::new(ProofNode {
                path_memo: Default::default(),
                parent: None,
                step: None,
                focused_branch: BranchId::ROOT,
                depth: 0,
                split_branches: Vec::new(),
            }),
        };
        if crate::surface::proof_trace::enabled_for(self.claim_label()) {
            crate::surface::proof_trace::register_scope(
                Arc::as_ptr(&body.node) as usize,
                self.trace_lineage(self.claim_label())
                    .expect("trace enabled"),
                Box::new(self.node.clone()),
            );
        }
        let scope = ProofScope {
            root: self.clone(),
            structure: Box::new(ProofScopeStructure::Have {
                name: None,
                proposition,
                kernel,
            }),
            body,
            introduced_facts: Vec::new(),
            loop_entry_goal: None,
        };
        // The lowering result is also the checked report used by the
        // presentation adapter. Validate it against the fresh body's actual
        // kernel goal before installing its presentation-only metadata.
        scope.with_reported_goal_introductions(&body_kernel, body_introductions)
    }

    /// Opens one composite resource body as an execution scope. Entry is an
    /// audited representation transition, not a separately serialized
    /// `unfold`; the child Proof starts a fresh lineage and the eventual join
    /// records the child certificate inside one `Open` step.
    pub(in crate::surface::proof) fn begin_open(
        &self,
        resource: impl Into<OpenTarget>,
        source_index: usize,
    ) -> Result<ProofScope<'a>, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("`with` requires an execution-frontier proof"));
        };
        self.require_execution_frontier("`with`")?;
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("execution-frontier proof lost its semantic state"))?;
        if execution.core.frontier.is_at_function_exit() {
            return Err(self.step_error("`with` must begin before execution reaches function exit"));
        }
        let resource = resource.into();
        let (state, introduced_facts, restoration) = match &resource {
            OpenTarget::Iterated(target) => {
                let (transition, restoration) = self.open_iterated_scope(target)?;
                (
                    self.publish_checked_transition(transition)?,
                    Vec::new(),
                    restoration,
                )
            }
            OpenTarget::Composite(resource @ ResourceClause::Named { .. }) => {
                let (transition, restoration) =
                    self.open_named_instance(resource, &execution.core.state)?;
                let introduced = transition.added_facts.clone();
                let state = self.publish_checked_transition(transition)?;
                (state, introduced, restoration)
            }
            OpenTarget::Composite(resource) => {
                let before_facts = self.facts().clone();
                let checked = open_composite_resource_for_proof(
                    context.resource_environment,
                    Some((context.function, execution.core.reached_state())),
                    resource,
                    resource,
                    context.parameter_binding(),
                    (*execution.core.state).clone(),
                    self.facts().clone(),
                    &mut execution.presentation.surface_propositions,
                    context.spec_definitions,
                    context.claim_label.printed(),
                    context.tactic_index,
                )?;
                self.record_checked_unfold(
                    &mut execution,
                    context,
                    &before_facts,
                    &checked,
                    "with",
                )?;
                let introduced_facts = checked.added_facts.clone();
                let state = self
                    .state
                    .publish_checked_frontier_transition(
                        checked.facts,
                        execution,
                        checked.added_facts.clone(),
                        checked.added_facts,
                    )
                    .map_err(|error| self.execution_update_error("`with`", error))?;
                (
                    state,
                    introduced_facts,
                    OpenResourceRestoration::Declared {
                        preserve_exposed_body: checked.body_was_already_exposed,
                    },
                )
            }
        };
        let body = Proof {
            site: self.site.nested(ProofStepBlock::Open),
            context: self.context.clone(),
            state,
            node: Arc::new(ProofNode {
                path_memo: Default::default(),
                parent: None,
                step: None,
                focused_branch: self.focused_branch_id(),
                depth: 0,
                split_branches: Vec::new(),
            }),
        };
        Ok(ProofScope {
            root: self.clone(),
            structure: Box::new(ProofScopeStructure::Open {
                resource,
                source_index,
                restoration,
            }),
            body,
            introduced_facts,
            loop_entry_goal: None,
        })
    }
}

#[path = "../driver/branches.rs"]
mod driver;
