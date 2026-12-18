//! `ProofScope`: scoped proof construction over a parent `Proof`.

use super::*;

fn is_cases_join(step: &ProofStep) -> bool {
    matches!(
        step,
        ProofStep::Cases { .. }
            | ProofStep::Dispatch {
                labels: DispatchLabels::Cases(_),
                ..
            }
    )
}

fn spell_resource_clause(resource: &ResourceClause, message: &str) -> String {
    match resource {
        ResourceClause::Named { resource, .. }
        | ResourceClause::Quantified { resource, .. }
        | ResourceClause::Conditional { resource, .. } => spell_resource_clause(resource, message),
        ResourceClause::Declared { name, .. } => {
            let spelling = crate::surface::describe_resource_clause(resource);
            message.replace(
                &format!("{name}(...)"),
                spelling.strip_prefix("view ").unwrap_or(&spelling),
            )
        }
        _ => message.to_string(),
    }
}

/// Give the internal binary pieces of a wide `cases` the same interface,
/// so certificate printing flattens them back to the written arm list.
fn retain_return_join_interface(step: &mut ProofStep, assertions: &[ProofAssertion]) -> bool {
    match step {
        ProofStep::Cases {
            ensuring,
            left_proof,
            ..
        } => {
            *ensuring = Some(assertions.to_vec());
            if let [inner @ ProofStep::Cases { .. }] = left_proof.steps_mut().as_mut_slice() {
                retain_return_join_interface(inner, assertions);
            }
        }
        ProofStep::If { ensuring, .. } | ProofStep::Match { ensuring, .. } => {
            *ensuring = Some(assertions.to_vec());
        }
        _ => return false,
    }
    true
}

struct JoinFacts<'a> {
    common: Vec<(Proposition, SyntaxProposition)>,
    // A complete return-state partition retains the interface on its split.
    // An arm of an open split retains just the checked interface proof body.
    return_interface: Option<&'a [ProofAssertion]>,
}

impl<'a> Proof<'a> {
    /// The maintenance driver keeps the checked resource lease on its
    /// own path until restoration, including C transfers.
    pub(in crate::surface::proof) fn enter_maintenance_resource_scope(
        &self,
        resource: ResourceClause,
    ) -> Result<Self, ClickError> {
        let scope = self.begin_open(resource.clone(), usize::MAX)?;
        let ProofScopeStructure::Open { restoration, .. } = scope.structure.as_ref() else {
            unreachable!("with opens a resource scope");
        };
        let restoration = restoration.clone();
        let mut opened = self.with_kernel_state(scope.body.state);
        if !matches!(
            restoration,
            OpenResourceRestoration::Declared {
                preserve_exposed_body: true
            }
        ) {
            opened.node = ProofNode::step_child(
                &self.node,
                self.focused_branch_id(),
                Arc::new(ProofStep::UnfoldResource(resource.clone())),
            );
        }
        let (opened, ()) = opened.edit_execution_presentation(|presentation| {
            presentation.maintenance_scope = Some(Arc::new(MaintenanceResourceScope {
                resource,
                restoration,
                enclosing: presentation.maintenance_scope.clone(),
            }));
        })?;
        Ok(opened)
    }

    pub(in crate::surface::proof) fn leave_maintenance_resource_scope(
        &self,
        expected: Option<&ResourceClause>,
    ) -> Result<Self, ClickError> {
        let scope = self
            .execution()
            .and_then(|execution| execution.presentation.maintenance_scope.clone())
            .ok_or_else(|| self.step_error("maintenance resource restoration has no open scope"))?;
        if expected.is_some_and(|resource| resource != &scope.resource) {
            return Err(self.step_error("maintenance resource scopes must close in order"));
        }
        let restored = if self.is_at_function_exit() {
            self.defer_post_execution_source_tactic(
                0,
                usize::MAX,
                PostExecutionTactic::CloseOpen {
                    resource: scope.resource.clone().into(),
                    restoration: Some(scope.restoration.clone()),
                    retain_deferred_body: false,
                    emit_fold: true,
                },
                None,
            )?
        } else {
            match &scope.restoration {
                OpenResourceRestoration::Named(instance)
                    if self.holds_open_instance(instance)? =>
                {
                    self.clone()
                }
                OpenResourceRestoration::Named(instance) => {
                    self.apply_explicit_open_instance_fold(&scope.resource, instance)?
                }
                OpenResourceRestoration::Iterated(_) => {
                    unreachable!("detached maintenance scopes only open composites")
                }
                OpenResourceRestoration::Declared {
                    preserve_exposed_body,
                } => {
                    let region = ProofScope {
                        root: self.clone(),
                        body: self.clone(),
                        introduced_facts: Vec::new(),
                        loop_entry_goal: None,
                        structure: Box::new(ProofScopeStructure::Open {
                            resource: scope.resource.clone().into(),
                            source_index: usize::MAX,
                            restoration: scope.restoration.clone(),
                        }),
                    };
                    let checked = region.close_open_scope_from(
                        self,
                        &scope.resource.clone().into(),
                        usize::MAX,
                        &scope.restoration,
                    )?;
                    let mut restored = self.with_kernel_state(checked.state);
                    if !preserve_exposed_body {
                        restored.node = ProofNode::step_child(
                            &self.node,
                            self.focused_branch_id(),
                            Arc::new(ProofStep::FoldResource(scope.resource.clone())),
                        );
                    }
                    restored
                }
            }
        };
        Ok(restored
            .edit_execution_presentation(|presentation| {
                presentation.maintenance_scope = scope.enclosing.clone();
            })?
            .0)
    }

    pub(in crate::surface::proof) fn restore_maintenance_scopes(
        mut self,
    ) -> Result<Self, ClickError> {
        while self
            .execution()
            .is_some_and(|execution| execution.presentation.maintenance_scope.is_some())
        {
            self = self.leave_maintenance_resource_scope(None)?;
        }
        Ok(self)
    }
}

impl<'a> ProofScope<'a> {
    pub(in crate::surface::proof) fn is_complete(&self) -> bool {
        self.body.is_complete()
    }

    /// Retains the source body's completion, weakened only by the implication
    /// prefix consumed when this exact entry obligation was selected.
    pub(in crate::surface::proof) fn completed_loop_entry_goal(
        &self,
    ) -> Result<crate::kernel::proof::CheckedProposition, ClickError> {
        let (goal, prefix_len) = self
            .loop_entry_goal
            .as_ref()
            .ok_or_else(|| self.root.step_error("scope is not a loop entry judgment"))?;
        self.body
            .completed_proposition()?
            .with_implication_prefix(goal.proposition(), *prefix_len)
            .ok_or_else(|| {
                self.root
                    .step_error("completed body does not match its loop entry judgment")
            })
    }

    pub(in crate::surface::proof) fn goal(&self) -> Option<&Proposition> {
        self.body.goal()
    }

    /// The selected nested proof, also retained when a written check fails.
    /// Borrowing its persistent handle preserves the exact goal and context
    /// without rebuilding them from the enclosing execution frontier.
    pub(in crate::surface::proof) fn body(&self) -> &Proof<'a> {
        &self.body
    }

    /// Scope a checked introduction before publishing this nested proof.
    pub(in crate::surface::proof) fn finish_generated_intro(
        mut self,
        parent: &Proof<'a>,
        introduced: &Proof<'a>,
    ) -> Result<Self, ClickError> {
        self.body = parent.finish_generated_intro(introduced, self.body)?;
        Ok(self)
    }

    /// Attributes the next checked execution operation inside this scope to
    /// its own source tactic without changing the enclosing scope root.
    pub(in crate::surface::proof) fn with_execution_tactic_index(
        &self,
        tactic_index: usize,
    ) -> Result<Self, ClickError> {
        let mut next = self.clone();
        next.body = self.body.with_execution_tactic_index(tactic_index)?;
        Ok(next)
    }

    /// Opens another composite resource from this scope's current checked
    /// body. The returned nested scope can only rejoin through `join_nested`,
    /// which checks that it descends from this exact body.
    pub(in crate::surface::proof) fn begin_open(
        &self,
        resource: OpenTarget,
        source_index: usize,
    ) -> Result<ProofScope<'a>, ClickError> {
        self.body.begin_open(resource, source_index)
    }

    /// Associates the checked lowering metadata reported by a refused
    /// requirement with an already-open `have` body.
    ///
    /// The requirement is checked against the body's actual lowered kernel
    /// goal before any presentation is installed.  This keeps a synthesized
    /// spelling from becoming proof authority: a mismatch is rejected while
    /// the scope (including its semantic state and lineage) remains
    /// unchanged.  The introduction chain is presentation-only and may be
    /// absent when the lowering did not record one.
    pub(in crate::surface::proof) fn with_reported_goal_introductions(
        &self,
        reported: &Proposition,
        introductions: Option<crate::kernel::LoweringIntroductions>,
    ) -> Result<Self, ClickError> {
        let actual = self.body.goal().ok_or_else(|| {
            self.root
                .step_error("reported requirement has no proposition goal")
        })?;
        if !crate::kernel::proof::propositions_are_alpha_equal(actual, reported) {
            return Err(self
                .root
                .step_error("synthesized `have` goal does not match its reported requirement"));
        }
        let Some(introductions) = introductions else {
            return Ok(self.clone());
        };
        // Walk the focused introduction path, rather than collecting every
        // quantifier in the proposition. A quantifier in an unrelated
        // connective branch is not reachable by `intro` and must not be used
        // to bind a reported introduction.
        let contradiction_goal =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true);
        let mut cursor = actual;
        let introductions = introductions
            .into_iter()
            .map(|introduction| match introduction {
                crate::kernel::LoweringIntroduction::PathFactGuard
                | crate::kernel::LoweringIntroduction::ObligationGuard
                | crate::kernel::LoweringIntroduction::WrittenImplication => {
                    let Proposition::Implies(_, body) = cursor else {
                        return Err(self.root.step_error(
                            "reported introductions do not match the nested `have` path",
                        ));
                    };
                    cursor = body;
                    Ok(introduction)
                }
                crate::kernel::LoweringIntroduction::WrittenNegation
                | crate::kernel::LoweringIntroduction::ComparisonNegation => {
                    let Proposition::Not(_) = cursor else {
                        return Err(self.root.step_error(
                            "reported introductions do not match the nested `have` path",
                        ));
                    };
                    // Negation is the end of the reported head chain.
                    cursor = &contradiction_goal;
                    Ok(introduction)
                }
                crate::kernel::LoweringIntroduction::WrittenUniversal {
                    name,
                    pointer,
                    integer,
                    range,
                    ..
                } => {
                    let Proposition::ForAll {
                        var: variable,
                        sort,
                        body,
                        ..
                    } = cursor
                    else {
                        return Err(self.root.step_error(
                            "reported introductions do not match the nested `have` binders",
                        ));
                    };
                    let expected = match sort {
                        crate::kernel::Sort::Integer => (false, true),
                        crate::kernel::Sort::ProgramInt32
                        | crate::kernel::Sort::ProgramInt64
                        | crate::kernel::Sort::ProgramInteger(_)
                        | crate::kernel::Sort::Algebraic(_) => (false, false),
                        crate::kernel::Sort::ProgramPointer(_)
                        | crate::kernel::Sort::ProgramObjectPointer(_, _) => (true, false),
                        _ => {
                            return Err(self.root.step_error(
                                "reported introductions use an unsupported `have` binder sort",
                            ));
                        }
                    };
                    if (pointer, integer) != expected {
                        return Err(self.root.step_error(
                            "reported introductions use inconsistent `have` binder flags",
                        ));
                    }
                    cursor = body;
                    Ok(crate::kernel::LoweringIntroduction::WrittenUniversal {
                        name,
                        variable: **variable,
                        pointer,
                        integer,
                        range,
                    })
                }
            })
            .collect::<Result<crate::kernel::LoweringIntroductions, ClickError>>()?;
        if matches!(
            cursor,
            Proposition::Implies(_, _) | Proposition::Not(_) | Proposition::ForAll { .. }
        ) {
            return Err(self
                .root
                .step_error("reported introductions omit a reachable nested `have` step"));
        }
        let mut next = self.clone();
        next.body = next
            .body
            .with_recorded_goal_introductions(Some(introductions));
        Ok(next)
    }

    /// Incorporates one completed proposition or resource scope rooted at the
    /// current body as the outer scope's next checked structural node.
    ///
    /// This is the scope analogue of `Proof::apply_step`: callers cannot
    /// replace the body with an unrelated checked proof or skip intervening
    /// nodes. The nested join owns its exact `Have` certificate and exposes
    /// only that operation's output-sized fact delta to the outer scope.
    pub(in crate::surface::proof) fn join_nested(
        &self,
        nested: ProofScope<'a>,
    ) -> Result<Self, ClickError> {
        self.require_nested_root(&nested)?;
        let body = nested.join()?;
        self.join_nested_result(body)
    }

    /// Incorporate the direct successor produced by the nested scope's close.
    pub(in crate::surface::proof) fn join_nested_result(
        &self,
        body: Proof<'a>,
    ) -> Result<Self, ClickError> {
        let Some(parent) = body.node.parent.as_ref() else {
            return Err(self
                .root
                .step_error("nested proof scope produced a root without lineage"));
        };
        if !Arc::ptr_eq(parent, &self.body.node) {
            return Err(self
                .root
                .step_error("nested proof scope did not produce one direct checked successor"));
        }
        let mut next = self.clone();
        if matches!(self.structure.as_ref(), ProofScopeStructure::Open { .. }) {
            for fact in body.added_facts() {
                if !next.introduced_facts.contains(fact) {
                    next.introduced_facts.push(fact.clone());
                }
            }
        }
        next.body = body;
        Ok(next)
    }

    pub(in crate::surface::proof) fn require_nested_root(
        &self,
        nested: &ProofScope<'a>,
    ) -> Result<(), ClickError> {
        if !Arc::ptr_eq(&nested.root.context, &self.body.context)
            || !nested.root.state.shares_state_with(&self.body.state)
            || !Arc::ptr_eq(&nested.root.node, &self.body.node)
        {
            return Err(self
                .root
                .step_error("nested proof scope is not rooted at the current scope body"));
        }
        Ok(())
    }

    /// Opens the C branch at this scope body's frontier as an in-`Proof`
    /// sibling split. The returned proof advances by focusing each recorded
    /// arm; `join_execution_split` accepts the direct joined successor.
    pub(in crate::surface::proof) fn split_execution_branch(
        &self,
    ) -> Result<(Proof<'a>, ExecutionSplit<'a>), ClickError> {
        self.body.split_focused_execution_branch()
    }

    /// Prepares a join at function entry on the scope body's checked state.
    pub(in crate::surface::proof) fn prepare_entry_interface(mut self) -> Result<Self, ClickError> {
        self.body = self.body.prepare_entry_interface()?;
        Ok(self)
    }

    /// Opens a proof-level case split at this scope body's frontier. The
    /// returned proof advances by focusing each recorded case;
    /// `join_execution_if` accepts the direct joined successor.
    pub(in crate::surface::proof) fn split_execution_if(
        &self,
        condition: SyntaxProposition,
    ) -> Result<(Proof<'a>, ExecutionProofCaseSplit<'a>), ClickError> {
        self.body.split_focused_execution_if(condition)
    }

    /// Checks a model match on this body's exact marker, then retains its
    /// direct checked successor. The ordinary match driver owns the arms,
    /// their certificates, and their join; the scope still owns its close.
    pub(in crate::surface::proof) fn try_execution_match(
        &self,
        source_index: usize,
        advance: impl FnOnce(Proof<'a>) -> Driven<Proof<'a>>,
    ) -> Driven<Self> {
        let prepared = self.body.prepare_execution_match(source_index)?;
        self.advance_execution_join(
            prepared,
            |step| matches!(step, ProofStep::Match { .. }),
            advance,
        )
    }

    pub(in crate::surface::proof) fn try_execution_case_join(
        &self,
        disjunction: bool,
        advance: impl FnOnce(Proof<'a>) -> Driven<Proof<'a>>,
    ) -> Driven<Self> {
        self.advance_execution_join(
            self.body.clone(),
            |step| {
                if disjunction {
                    is_cases_join(step)
                } else {
                    matches!(step, ProofStep::If { .. })
                }
            },
            advance,
        )
    }

    pub(in crate::surface::proof) fn try_execution_switch_join(
        &self,
        advance: impl FnOnce(Proof<'a>) -> Driven<Proof<'a>>,
    ) -> Driven<Self> {
        self.advance_execution_join(
            self.body.clone(),
            |step| {
                matches!(
                    step,
                    ProofStep::Dispatch {
                        labels: DispatchLabels::Switch(_),
                        ..
                    }
                )
            },
            advance,
        )
    }

    pub(in crate::surface::proof) fn try_execution_outcome_join(
        &self,
        advance: impl FnOnce(Proof<'a>) -> Driven<Proof<'a>>,
    ) -> Driven<Self> {
        self.advance_execution_join(
            self.body.clone(),
            |step| matches!(step, ProofStep::CallOutcomes { .. }),
            advance,
        )
    }

    fn advance_execution_join(
        &self,
        prepared: Proof<'a>,
        is_join: impl FnOnce(&ProofStep) -> bool,
        advance: impl FnOnce(Proof<'a>) -> Driven<Proof<'a>>,
    ) -> Driven<Self> {
        let marker = prepared.checkpoint();
        let body = match advance(prepared)? {
            Ok(body) => body,
            Err(decline) => return Ok(Err(decline)),
        };
        let follows_marker = |parent: &Arc<ProofNode>| {
            Arc::ptr_eq(parent, &marker.node)
                // A disjunction split can first prove coverage with one `have`.
                || (body.node.step.as_deref().is_some_and(is_cases_join)
                    && matches!(parent.step.as_deref(), Some(ProofStep::Have { .. }))
                    && parent.parent.as_ref().is_some_and(|node| Arc::ptr_eq(node, &marker.node)))
        };
        if !body.node.parent.as_ref().is_some_and(follows_marker)
            || !body.node.step.as_deref().is_some_and(is_join)
            || !Arc::ptr_eq(&body.context, &marker.context)
            || body.focused_branch_id() != marker.node.focused_branch
        {
            return Err(self.root.step_error(
                "execution join did not produce one direct checked successor of this scope body",
            ));
        }
        let mut next = self.clone();
        for fact in body.added_facts() {
            if !next.introduced_facts.contains(fact) {
                next.introduced_facts.push(fact.clone());
            }
        }
        next.body = body;
        Ok(Ok(next))
    }

    /// Joins an advanced in-`Proof` execution split as the next direct
    /// structural node of this scope. The split's marker identity prevents
    /// a region searched from a sibling scope from being spliced here, and
    /// only the audited join's output-sized fact delta is exposed.
    pub(in crate::surface::proof) fn join_execution_split(
        &self,
        advanced: &Proof<'a>,
        record: &ExecutionSplit<'a>,
        empty: bool,
        ensuring: Option<Vec<ProofAssertion>>,
    ) -> Result<Self, ClickError> {
        let body = advanced.join_focused_execution_split(record, empty, ensuring)?;
        let Some(parent) = body.node.parent.as_ref() else {
            return Err(self
                .root
                .step_error("execution branch join produced a root without lineage"));
        };
        if !Arc::ptr_eq(parent, &self.body.node) {
            return Err(self
                .root
                .step_error("execution branch join did not produce one direct checked successor"));
        }
        let mut next = self.clone();
        for fact in body.added_facts() {
            if !next.introduced_facts.contains(fact) {
                next.introduced_facts.push(fact.clone());
            }
        }
        next.body = body;
        Ok(next)
    }

    pub(in crate::surface::proof) fn note_trace_join_continuation_arm(&self, arm: Option<usize>) {
        self.body.note_trace_join_continuation_arm(arm);
    }

    /// Applies an already-expanded logical C branch inside this resource
    /// scope without constructing or comparing a parallel certificate.
    /// Whether the scope body's frontier is the C `if` whose condition is
    /// `surface_condition`.
    pub(in crate::surface::proof) fn frontier_is_execution_branch(
        &self,
        surface_condition: &SyntaxProposition,
    ) -> Result<bool, ClickError> {
        self.body.frontier_is_execution_branch(surface_condition)
    }

    /// Incorporate the direct branch successor after the driver runs its arms.
    pub(in crate::surface::proof) fn with_completed_execution_if(
        &self,
        body: Proof<'a>,
    ) -> Result<Self, ClickError> {
        let Some(parent) = body.node.parent.as_ref() else {
            return Err(self
                .root
                .step_error("expanded execution branch produced a root without lineage"));
        };
        if !Arc::ptr_eq(parent, &self.body.node) {
            return Err(self.root.step_error(
                "expanded execution branch did not produce one direct checked successor",
            ));
        }
        #[cfg(test)]
        CHECKED_EXPANDED_EXECUTION_IFS.with(|count| count.set(count.get() + 1));
        let mut next = self.clone();
        for fact in body.added_facts() {
            if !next.introduced_facts.contains(fact) {
                next.introduced_facts.push(fact.clone());
            }
        }
        next.body = body;
        Ok(next)
    }

    pub(in crate::surface::proof) fn checkpoint(&self) -> ProofCheckpoint<'a> {
        self.body.checkpoint()
    }

    pub(in crate::surface::proof) fn certificate_since(
        &self,
        checkpoint: &ProofCheckpoint<'a>,
    ) -> Result<ProofCertificate, ClickError> {
        self.body.certificate_since(checkpoint)
    }

    /// Runs the migrated `close()` search inside the nested proof and retains
    /// the accepted descendant directly.
    /// Whether execution inside the scope reached function exit.
    pub(in crate::surface::proof) fn is_at_function_exit(&self) -> bool {
        self.body.is_at_function_exit()
    }

    /// Schedules an ordered outcome operation written inside the scope
    /// body after execution reached function exit; the body's deferred
    /// operations follow the scope through its join to finalization.
    pub(in crate::surface::proof) fn defer_post_execution_source_tactic(
        &self,
        tactic_index: usize,
        source_index: usize,
        tactic: PostExecutionTactic,
        expansion_capture: Option<&mut ExpansionCapture>,
    ) -> Result<Self, ClickError> {
        let body = self.body.defer_post_execution_source_tactic(
            tactic_index,
            source_index,
            tactic,
            expansion_capture,
        )?;
        let mut next = self.clone();
        next.body = body;
        Ok(next)
    }

    /// Closes without scheduling proofs. Missing resource-body facts are
    /// reported through the ordinary obligation channel for the driver.
    /// Closes a completed nested proof and makes its checked proposition
    /// available in the enclosing proof while retaining the exact body.
    pub(in crate::surface::proof) fn join(self) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        let _operation = crate::kernel::search::FastOperationScope::enter("join");
        #[cfg(test)]
        CHECKED_HAVE_OPERATIONS.with(|count| count.set(count.get() + 1));
        self.join_inner(None)
    }

    /// Finish the proposition proof that checked a return join. It retains
    /// the written split and its checked arm certificates for replay.
    pub(in crate::surface::proof) fn join_return_interface(
        mut self,
        body: Proof<'a>,
        assertions: &[ProofAssertion],
        common: Vec<(Proposition, SyntaxProposition)>,
    ) -> Result<Proof<'a>, ClickError> {
        self.body = body;
        self.join_inner(Some(JoinFacts {
            common,
            return_interface: Some(assertions),
        }))
    }

    pub(in crate::surface::proof) fn join_proposition_interface_arm(
        mut self,
        body: Proof<'a>,
        common: Vec<(Proposition, SyntaxProposition)>,
    ) -> Result<Proof<'a>, ClickError> {
        body.certificate_since(&self.body.checkpoint())?;
        self.body = body;
        self.join_inner(Some(JoinFacts {
            common,
            return_interface: None,
        }))
    }

    /// Leave the interface goal at `finish()`. The arm keeps its checked
    /// prefix and the facts proved in its original scope.
    pub(in crate::surface::proof) fn finish_proposition_interface_arm(
        &self,
        all_cases: &Proof<'a>,
        prefix: &Proof<'a>,
        completed: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let (Some(Obligation::Proposition(entry)), Some(Obligation::Proposition(exit))) = (
            self.body.focused_obligation(),
            all_cases.focused_obligation(),
        ) else {
            return Err(self.root.step_error("`finish()` lost its interface goal"));
        };
        if all_cases.state().open_branches().has_closed_branch()
            || self.body.focused_branch_id() != all_cases.focused_branch_id()
            || entry.introduced_antecedents != exit.introduced_antecedents
            || entry.surface_bindings != exit.surface_bindings
        {
            return Err(self.root.step_error(
                "`finish()` cannot carry assumptions introduced for the interface into the enclosing goal",
            ));
        }
        let marker = self.body.checkpoint();
        all_cases.certificate_since(&marker)?;
        let certificate = prefix.certificate_since(&marker)?;
        let mut facts = all_cases.facts().clone();
        let proved_interface = match (&*self.structure, completed) {
            (
                ProofScopeStructure::Have {
                    proposition,
                    kernel,
                    ..
                },
                true,
            ) if prefix.is_complete() => {
                facts = facts.with_kernel_checked_have(kernel.clone());
                Some((proposition, kernel))
            }
            (_, false) => None,
            _ => {
                return Err(self
                    .root
                    .step_error("`finish()` lost its checked interface"));
            }
        };
        let obligation = self
            .root
            .focused_obligation()
            .cloned()
            .ok_or_else(|| self.root.step_error("`finish()` lost its enclosing goal"))?;
        let state = self
            .root
            .state
            .replace_focused_obligation_and_facts(obligation, facts)
            .map_err(|_| self.root.step_error("`finish()` lost its enclosing goal"))?
            .with_locals(all_cases.state().locals().clone());
        let mut proof = self.root.with_kernel_state(state);
        for step in certificate.into_steps() {
            proof.node =
                ProofNode::step_child(&proof.node, proof.focused_branch_id(), Arc::new(step));
        }
        if let Some((proposition, kernel)) = proved_interface {
            proof = proof.with_local_surface_fact(proposition, kernel)?;
        }
        Ok(proof)
    }

    /// Retain a completed search descendant of this proposition scope.
    pub(in crate::surface::proof) fn join_with_completed_body(
        mut self,
        body: Proof<'a>,
    ) -> Result<Proof<'a>, ClickError> {
        if !matches!(self.structure.as_ref(), ProofScopeStructure::Have { .. }) {
            return Err(self.root.step_error("expected a proposition scope"));
        }
        body.certificate_since(&self.body.checkpoint())?;
        self.body = body;
        self.join()
    }

    /// Defer binding until the body has proved the proposition.
    pub(in crate::surface::proof) fn name_have(mut self, binding: Option<String>) -> Self {
        let ProofScopeStructure::Have { name, .. } = self.structure.as_mut() else {
            unreachable!("expected have scope")
        };
        *name = binding;
        self
    }

    fn carry_have_into_frontier(
        execution: &mut ExecutionProofState,
        proposition: &SyntaxProposition,
        kernel: &Proposition,
    ) -> Result<(), ClickError> {
        execution
            .presentation
            .surface_propositions
            .record_lowering(proposition, kernel)?;
        execution
            .presentation
            .surface_record
            .retained_have_facts
            .push(Arc::new(kernel.clone()));
        Ok(())
    }

    fn join_inner(self, returned: Option<JoinFacts<'_>>) -> Result<Proof<'a>, ClickError> {
        // A loop entry goal joins only the body its scope proved. The guards
        // `begin_loop_entry_goal` removed were already facts, and the entry
        // judgment for declaration i lists every earlier declaration as a
        // guard, so adding that whole judgment would cost each join work in
        // proportion to the number of earlier declarations. The planner keeps
        // the guarded judgment through `completed_loop_entry_goal`.
        match *self.structure {
            ProofScopeStructure::Have {
                name,
                proposition,
                kernel,
            } => {
                if !self.body.is_complete() {
                    return Err(self
                        .root
                        .step_error("cannot close `have`: nested proof is incomplete"));
                }
                let mut body = self.body.certificate();
                let mut facts = self.root.facts().clone();
                facts = facts.with_kernel_checked_have(kernel.clone());
                let mut checked_facts = vec![kernel.clone()];

                let mut shared_spellings = Vec::new();
                if let Some(JoinFacts { common, .. }) = &returned {
                    // Facts with a case-local name, including constructor
                    // fields, cannot be written in the enclosing scope.
                    for (fact, surface) in common {
                        if facts.contains_top_level(fact) || fact.is_kernel_authority() {
                            continue;
                        }
                        if !self
                            .root
                            .lower_proposition_spelling(surface)
                            .is_ok_and(|lowered| {
                                crate::kernel::proof::propositions_are_alpha_equal(&lowered, fact)
                            })
                        {
                            continue;
                        }
                        facts = facts.with_kernel_checked_have(fact.clone());
                        checked_facts.push(fact.clone());
                        shared_spellings.push((surface.clone(), fact.clone()));
                    }
                }
                let mut node = self.root.node.clone();
                if let Some(join) = &returned
                    && (join.return_interface.is_none()
                        || !shared_spellings.is_empty()
                        || (join
                            .return_interface
                            .is_some_and(|assertions| !assertions.is_empty())
                            && matches!(body.steps().last(), Some(ProofStep::Match { .. }))))
                {
                    if let Some(assertions) = join.return_interface {
                        let Some(split) = body.steps_mut().last_mut() else {
                            return Err(self.root.step_error("return join lost its checked split"));
                        };
                        // A bare join was checked as a proof of true. Its
                        // successful arms close that goal. Retain the checked
                        // proposition so their closers still have a goal.
                        let goal;
                        let assertions = if assertions.is_empty() {
                            goal = [ProofAssertion::Fact(proposition.clone())];
                            &goal[..]
                        } else {
                            assertions
                        };
                        if !retain_return_join_interface(split, assertions) {
                            return Err(self
                                .root
                                .step_error("return join expected a checked split"));
                        }
                    }
                    for step in body.into_steps() {
                        node = ProofNode::step_child(
                            &node,
                            self.root.focused_branch_id(),
                            Arc::new(step),
                        );
                    }
                } else {
                    node = ProofNode::step_child(
                        &node,
                        self.root.focused_branch_id(),
                        Arc::new(ProofStep::Have {
                            name: name.clone(),
                            proposition: proposition.clone(),
                            proof: Box::new(body),
                        }),
                    );
                }

                let mut obligation =
                    self.root.focused_obligation().cloned().ok_or_else(|| {
                        self.root.step_error("`have` scope goal is no longer open")
                    })?;
                // A pure proof has no frontier or outcome to spell the fact
                // on; its proof locals carry the spelling instead.
                let mut local_spellings = Vec::new();
                let execution = match (self.root.context.as_ref(), &obligation) {
                    // A `have` at an execution frontier publishes what the
                    // shared mid-execution law publishes: the proposition's
                    // lowering, its certificate fact, and any function-entry
                    // authority the checked fact or an explicit theorem
                    // application establishes for later statement checks.
                    (ProofContext::Execution(_), Obligation::Frontier(_)) => {
                        let mut execution = self
                            .root
                            .branch_execution()
                            .cloned()
                            .map(Arc::unwrap_or_clone)
                            .ok_or_else(|| {
                                self.root
                                    .step_error("`have` scope lost its execution frontier")
                            })?;
                        Self::carry_have_into_frontier(&mut execution, &proposition, &kernel)?;

                        Some(Arc::new(execution))
                    }
                    _ => self
                        .root
                        .focused_branch()
                        .expect("the checked scope has an open focused branch")
                        .state
                        .execution
                        .clone(),
                };
                let mut execution = execution;
                match &obligation {
                    Obligation::FunctionOutcome(outcome) => {
                        let completion = self.body.completed_proposition()?;
                        let mut retained = execution
                            .as_ref()
                            .ok_or_else(|| {
                                self.root
                                    .step_error("return proof lost its execution evidence")
                            })?
                            .as_ref()
                            .clone();
                        retained
                            .core
                            .record_return_proposition(
                                outcome.path_index,
                                completion,
                                self.root.facts(),
                            )
                            .map_err(|message| self.root.step_error(message))?;
                        execution = Some(Arc::new(retained));
                        let mut updated = outcome.clone();
                        let mut data = (*updated.data).clone();
                        data.surface_propositions
                            .record_lowering(&proposition, &kernel)?;
                        for (surface, fact) in &shared_spellings {
                            data.surface_propositions.record_lowering(surface, fact)?;
                        }
                        updated.data = Arc::new(data);
                        obligation = Obligation::FunctionOutcome(updated);
                    }
                    // A `have` inside a proposition scope (under `intro`, or
                    // a nested `have`) is spelled for the premise lookups
                    // later steps of that scope make, exactly as one at the
                    // scope's outcome or frontier is: a later `close()` can then
                    // cite it by its written form. The spelling is an index
                    // entry, not authority; a lookup still requires the kernel
                    // fact to be present.
                    Obligation::Proposition(goal) => {
                        if let Some(data) = &goal.outcome {
                            let mut updated = goal.clone();
                            let mut data = (**data).clone();
                            data.surface_propositions
                                .record_lowering(&proposition, &kernel)?;
                            for (surface, fact) in &shared_spellings {
                                data.surface_propositions.record_lowering(surface, fact)?;
                            }
                            updated.outcome = Some(Arc::new(data));
                            obligation = Obligation::Proposition(updated);
                        } else {
                            // A nested proposition borrows the frontier. Keep
                            // its spellings local so the join sees the exact
                            // execution that entered the split.
                            local_spellings.push((proposition.clone(), kernel.clone()));
                            local_spellings.extend(shared_spellings);
                        }
                    }
                    Obligation::Frontier(_) => {
                        if self.root.is_fixed_state_frontier() {
                            local_spellings.push((proposition.clone(), kernel.clone()));
                            local_spellings.extend(shared_spellings);
                        }
                    }
                }
                let state = self
                    .root
                    .state
                    .publish_checked_focused_transition(
                        obligation,
                        facts,
                        execution,
                        checked_facts.clone(),
                        checked_facts,
                    )
                    .map_err(|_| self.root.step_error("`have` scope goal is no longer open"))?;
                let trace_source =
                    crate::surface::proof_trace::enabled_for(self.root.claim_label())
                        .then(|| crate::surface::printing::source_click_proposition(&proposition));
                let mut successor = Proof {
                    site: self.root.site.clone(),
                    context: self.root.context.clone(),
                    state,
                    node,
                };
                if let Some(name) = name {
                    let mut locals = successor.state.locals().clone();
                    locals.named_facts.insert(
                        name,
                        Arc::new(NamedFact {
                            kernel: kernel.clone(),
                            written: self.root.fact_spelling(&proposition).clone(),
                        }),
                    );
                    successor = successor.with_kernel_state(successor.state.with_locals(locals));
                }
                for (surface, kernel) in &local_spellings {
                    successor = successor.with_local_surface_fact(surface, kernel)?;
                }
                if crate::surface::proof::raise_lower_audit::enabled() {
                    for fact in successor.state().checked_facts() {
                        if !fact.is_kernel_authority() {
                            successor.record_raise_lower_proposition("fact", fact, "have");
                        }
                    }
                    if let Some(goal) = successor.goal() {
                        successor.record_raise_lower_proposition("goal", goal, "have");
                    }
                }
                if let Some(source) = trace_source {
                    let location = self
                        .root
                        .site()
                        .path()
                        .unwrap_or_else(|| "checked have".into());
                    let node = crate::surface::proof_trace::trace_node_key(&successor.node);
                    let fact = successor.checked_trace_fact(kernel);
                    crate::surface::proof_trace::record(
                        node,
                        crate::surface::proof_trace::TraceStep {
                            header: format!("{location}: have {source}"),
                            source_tactic_path: self.root.site().source_tactic_path(),
                            call_source: None,
                            facts: vec![fact],
                            more_facts: 0,
                            frontier: None,
                            load: None,
                            read_equalities: Vec::new(),
                            read_context_changed: false,
                            transport: None,
                            resources: Vec::new(),
                            more_resources: 0,
                            origin: crate::surface::proof_trace::smart_origin(),
                            chosen: None,
                            forgotten_cells: Vec::new(),
                        },
                    );
                    crate::surface::proof_trace::record_body(
                        node,
                        crate::surface::proof_trace::TraceBody {
                            lineage: trace_path_lineage(
                                &self.body.node,
                                self.body.focused_branch_id(),
                            ),
                            _retained: Box::new(self.body.node.clone()),
                        },
                    );
                }
                Ok(successor)
            }
            ProofScopeStructure::Open {
                ref resource,
                source_index,
                ref restoration,
            } => self.close_open_scope_from(&self.body, resource, source_index, restoration),
        }
    }

    /// Restore the resource on one checked path without replacing its split
    /// lineage. The containing `with` certificate is assembled at the join.
    pub(in crate::surface::proof) fn restore_open_split_arm(
        &self,
        arm: Proof<'a>,
        emit_fold: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let ProofScopeStructure::Open {
            resource,
            source_index,
            restoration,
        } = self.structure.as_ref()
        else {
            return Err(self.root.step_error("expected a resource scope"));
        };
        if emit_fold
            && let (OpenTarget::Composite(resource), OpenResourceRestoration::Named(instance)) =
                (resource, restoration)
        {
            return if arm.holds_open_instance(instance)? {
                Ok(arm)
            } else {
                arm.apply_explicit_open_instance_fold(resource, instance)
            };
        }
        let mut scope = self.clone();
        scope.body = arm.clone();
        let restored = scope.close_open_scope_from(&arm, resource, *source_index, restoration)?;
        Ok(arm.with_kernel_state(restored.state))
    }

    pub(in crate::surface::proof) fn has_named_restoration(&self) -> bool {
        matches!(
            self.structure.as_ref(),
            ProofScopeStructure::Open {
                restoration: OpenResourceRestoration::Named(_),
                ..
            }
        )
    }

    /// Both arms have restored the open resource. Record the shared suffix
    /// in its sole reachable arm, after that arm's explicit restoration.
    pub(in crate::surface::proof) fn finish_open_split(
        &self,
        entry: &Proof<'a>,
        record: &ExecutionProofCaseSplit<'a>,
        terminal: Proof<'a>,
    ) -> Result<Proof<'a>, ClickError> {
        let [left, right] =
            terminal.partition_steps_since(&record.marker, record.split, record.arm_branches)?;
        let scope_step = record.case_condition.step(
            None,
            ProofCertificate::from_steps(left)?,
            ProofCertificate::from_steps(right)?,
        );
        entry.certificate_since(&self.body.checkpoint())?;
        let mut body = entry.certificate().into_steps();
        body.push(scope_step);
        let closed = terminal.join_focused_execution_if_terminal(record)?;
        self.finish_open_terminal_split(closed, ProofCertificate::from_steps(body)?)
    }

    /// Checks the C split on the scope body's lineage and retains the full
    /// body with the checked arm restorations.
    pub(in crate::surface::proof) fn finish_open_execution_split(
        &self,
        record: &ExecutionSplit<'a>,
        terminal: Proof<'a>,
    ) -> Result<Proof<'a>, ClickError> {
        let closed = terminal.join_focused_execution_split(record, false, None)?;
        closed.certificate_since(&self.body.checkpoint())?;
        let body = closed.certificate();
        self.finish_open_terminal_split(closed, body)
    }

    /// Retain the checked outcome split after each arm restored its scope.
    pub(in crate::surface::proof) fn finish_open_call_outcomes(
        &self,
        record: &ExecutionSplit<'a>,
        terminal: Proof<'a>,
    ) -> Result<Proof<'a>, ClickError> {
        let closed = terminal.join_focused_call_outcomes_terminal(record)?;
        closed.certificate_since(&self.body.checkpoint())?;
        let body = closed.certificate();
        self.finish_open_terminal_split(closed, body)
    }

    /// The direct successor check already retained the partition certificate.
    /// Both its private exits and its shared suffix restored the instance.
    pub(in crate::surface::proof) fn finish_restored_partition(
        &self,
    ) -> Result<Proof<'a>, ClickError> {
        self.finish_open_terminal_split(self.body.clone(), self.body.certificate())
    }

    fn finish_open_terminal_split(
        &self,
        closed: Proof<'a>,
        body: ProofCertificate,
    ) -> Result<Proof<'a>, ClickError> {
        let ProofScopeStructure::Open { resource, .. } = self.structure.as_ref() else {
            return Err(self.root.step_error("expected a resource scope"));
        };
        let node = ProofNode::step_child(
            &self.root.node,
            closed.focused_branch_id(),
            Arc::new(ProofStep::Open {
                resource: resource.clone(),
                proof: Box::new(body),
                deferred_tail: None,
            }),
        );
        Ok(Proof {
            site: self.root.site.clone(),
            context: self.root.context.clone(),
            state: closed.state,
            node,
        })
    }

    /// Closes this `with` scope from `body`, this scope's body or one that
    /// has gone on to prove a body fact the closing fold leaves open; the
    /// recorded scope keeps this scope's own body. At function exit the
    /// close is deferred until the outcome proof.
    pub(in crate::surface::proof) fn close_open_scope_from(
        &self,
        body: &Proof<'a>,
        resource: &OpenTarget,
        source_index: usize,
        restoration: &OpenResourceRestoration,
    ) -> Result<Proof<'a>, ClickError> {
        let ProofContext::Execution(context) = self.root.context.as_ref() else {
            unreachable!("a resource scope can only be created from an execution Proof")
        };
        let body_certificate = self.body.certificate();
        let deferred = body.is_at_function_exit();
        // The block's names end with it: the path's proof scope returns to
        // the one the block began in.
        let root_execution = self.root.execution();
        let state = if !deferred && let OpenResourceRestoration::Iterated(step) = restoration {
            body.restore_iterated_scope(step)?
                .state_with_scope_names_of(root_execution)
        } else if !deferred
            && let (OpenTarget::Composite(resource), OpenResourceRestoration::Named(instance)) =
                (resource, restoration)
        {
            if body.holds_open_instance(instance)? {
                body.state_with_scope_names_of(root_execution)
            } else {
                body.restore_open_instance(resource, instance)?
                    .state_with_scope_names_of(root_execution)
            }
        } else {
            let mut execution = body
                .branch_execution()
                .cloned()
                .map(Arc::unwrap_or_clone)
                .ok_or_else(|| {
                    self.root
                        .step_error("with block lost its execution frontier")
                })?;
            if let Some(root) = root_execution {
                execution
                    .presentation
                    .recorded_states
                    .restore_scope_names(root.presentation.recorded_states.scope_names().clone());
            }
            let mut facts = body.facts().clone();
            if deferred {
                // Expanded terminal `if` and `cases` can put their return
                // proofs after the scope's deferred restoration. A C
                // `branch` still ends the surrounding execution proof.
                if matches!(
                    execution.presentation.finished_execution_split,
                    Some("cases" | "if")
                ) {
                    execution.presentation.finished_execution_split =
                        root_execution.and_then(|root| root.presentation.finished_execution_split);
                }
                // Terminal matches already route deferred operations to their
                // lexical arms. Other scopes need their close to mark the end
                // of any operations they added after execution.
                let retain_deferred_body = self.root.branch_execution().is_some_and(|root| {
                    execution.presentation.post_execution_tactics.len()
                        > root.presentation.post_execution_tactics.len()
                }) && !ends_in_terminal_match(body_certificate.steps());
                execution.presentation.defer_post_execution(
                    context.tactic_index,
                    source_index,
                    PostExecutionTactic::CloseOpen {
                        resource: resource.clone(),
                        restoration: Some(restoration.clone()),
                        retain_deferred_body,
                        emit_fold: false,
                    },
                    Some(body.state.locals().values.clone()),
                );
            } else if let (
                OpenTarget::Composite(resource),
                OpenResourceRestoration::Declared {
                    preserve_exposed_body,
                },
            ) = (resource, restoration)
            {
                let before_facts = facts.clone();
                let pre_state = context
                    .old_reference_state(&execution.core.frontier, &execution.core.state)
                    .clone();
                let checked = close_open_resource_for_proof(
                    context.resource_environment,
                    resource,
                    context.claim_label.printed(),
                    context.tactic_index,
                    facts.clone(),
                    context.parameter_binding(),
                    &pre_state,
                    (*execution.core.state).clone(),
                    context.spec_definitions,
                    *preserve_exposed_body,
                )?;
                let lowered = lower_resource_clause_at_state(
                    resource,
                    context.parameter_binding(),
                    &checked.state,
                )?;
                // The `with(...)` clause spells no access, so it lowers
                // as owned, but the head returns to the closed state
                // with the access it was opened with. Record the head as
                // the state holds it, so a viewed open closes through the
                // same evidence an owned one does; the deferred close at
                // function exit already folds against the state.
                let selected = checked
                    .state
                    .resources()
                    .facts()
                    .iter()
                    .find(|fact| fact.resource() == lowered.resource())
                    .cloned()
                    .unwrap_or(lowered);
                let recorded = execution.core.record_resource_rewrite(
                    context.function,
                    context.arguments,
                    &before_facts,
                    &selected,
                    &checked.state,
                    &checked.facts,
                );
                recorded.map_err(|message| {
                    self.root.step_error(format!(
                        "kernel rejected checked resource close: {}",
                        spell_resource_clause(resource, &message)
                    ))
                })?;
                facts = checked.facts;
                execution.core.state = checked.state.into();
            }
            body.state
                .publish_checked_frontier_transition(
                    facts,
                    execution,
                    self.introduced_facts.clone(),
                    self.introduced_facts.clone(),
                )
                .map_err(|error| match error {
                    ExecutionUpdateError::NotFrontier | ExecutionUpdateError::MissingExecution => {
                        self.root
                            .step_error("with block lost its execution frontier")
                    }
                    ExecutionUpdateError::NotLoopBody
                    | ExecutionUpdateError::InvariantsAlreadyClosed => {
                        unreachable!("open-scope publication checks only frontier ownership")
                    }
                })?
        };
        // The successor's goal map came from the scope body, whose
        // cursor may have moved through a decided branch.
        let focused_branch = body.focused_branch_id();
        Ok(Proof {
            site: self.root.site.clone(),
            context: self.root.context.clone(),
            state,
            node: ProofNode::step_child(
                &self.root.node,
                focused_branch,
                Arc::new(ProofStep::Open {
                    resource: resource.clone(),
                    proof: Box::new(body_certificate),
                    deferred_tail: None,
                }),
            ),
        })
    }
}

impl<'a> Proof<'a> {
    /// Whether `intro` on this goal opens a range quantifier, which its
    /// lowering recorded was written `(lo..hi).all(|k| ...)`: the scope then
    /// also opens the membership guard. The membership implication must be
    /// the next head after the binder; leave any intervening lowering guard
    /// explicit.
    pub(in crate::surface::proof) fn opens_scoped_range(&self, introduced: &Self) -> bool {
        self.proposition_obligation().is_some_and(|goal| {
            matches!(
                goal.introductions.head(),
                Some(crate::kernel::LoweringIntroduction::WrittenUniversal { range: true, .. })
            )
        }) && matches!(self.goal(), Some(Proposition::ForAll { .. }))
            && introduced.proposition_obligation().is_some_and(|goal| {
                matches!(goal.proposition(), Proposition::Implies(_, _))
                    && matches!(
                        goal.introductions.head(),
                        None | Some(crate::kernel::LoweringIntroduction::WrittenImplication)
                    )
            })
    }

    /// Retain a generated introduction over the checked continuation that
    /// finished its goal. A written range's scope also opens its membership
    /// guard, so absorb that introduction when the continuation took it.
    pub(in crate::surface::proof) fn finish_generated_intro(
        &self,
        introduced: &Self,
        completed: Self,
    ) -> Result<Self, ClickError> {
        let range = self.opens_scoped_range(introduced);
        let continuation = completed.certificate_since(&introduced.checkpoint())?;
        let body = if range {
            match continuation.steps() {
                [ProofStep::Intro, body @ ..] => ProofCertificate::from_steps(body.to_vec())?,
                [ProofStep::IntroBlock { binder: None, body }] => body.as_ref().clone(),
                // If search proved the entire membership implication, retain
                // that proof as a fact inside the scope opened by the guard.
                // Recheck the shortened goal before publishing the replacement.
                _ => {
                    let Some(proposition) = introduced.surface_goal().cloned() else {
                        return Ok(completed);
                    };
                    let tactics = [
                        ProofTactic::Have(ProofHave {
                            name: None,
                            proposition: proposition.clone(),
                            proof: SourceProof::Script(continuation.to_proof_tactics()),
                        }),
                        ProofTactic::ApplyFact(proposition),
                        ProofTactic::CloseByFact,
                    ];
                    let opened = introduced.driver().apply_step(ProofStep::Intro)?;
                    let Some(Some(closed)) = attempt::candidate_outcome(
                        opened.driver().try_generated_linear_script(&tactics),
                    )?
                    else {
                        return Ok(completed);
                    };
                    return self.finish_scoped_intro(introduced, &opened, closed);
                }
            }
        } else {
            continuation
        };
        self.retain_scoped_intro(introduced, body, completed)
    }

    /// Retain a checked binder or premise, its optional range guard, and
    /// the body as a single scoped step.
    pub(in crate::surface::proof) fn finish_scoped_intro(
        &self,
        introduced: &Self,
        opened: &Self,
        completed: Self,
    ) -> Result<Self, ClickError> {
        let body = completed.certificate_since(&opened.checkpoint())?;
        self.retain_scoped_intro(introduced, body, completed)
    }

    fn retain_scoped_intro(
        &self,
        introduced: &Self,
        body: ProofCertificate,
        mut completed: Self,
    ) -> Result<Self, ClickError> {
        let opening = introduced.certificate_since(&self.checkpoint())?;
        let binder = match opening.steps() {
            [ProofStep::Intro] => None,
            [ProofStep::IntroAs(name)] => Some(SurfaceBinder::Written(name.clone())),
            [ProofStep::IntroBinder(binder)] => Some(binder.clone()),
            _ => return Err(self.step_error("scoped intro did not record its introduction")),
        };
        completed.state = completed.state.with_locals(self.state.locals().clone());
        completed.node = ProofNode::step_child(
            &self.node,
            self.focused_branch_id(),
            Arc::new(ProofStep::IntroBlock {
                binder,
                body: Box::new(body),
            }),
        );
        Ok(completed)
    }

    /// Retain a completed descendant of this focused proposition goal as a `have`.
    /// The checked descendant supplies the evidence; its certificate is only
    /// serialized evidence and is never executed again.
    ///
    /// `conclusions` are the completed application's other guarantees as the
    /// caller would write them, in the order the application produced them.
    /// An application adds every guarantee of its theorem, so each one the
    /// completed step actually added is retained beside the goal as its own
    /// `have` over the same body. Nothing is checked again: a conclusion is
    /// published only when it is one of the facts the checked step reported
    /// adding, matched in one ordered pass.
    #[cfg(test)]
    pub(in crate::surface::proof) fn retain_completed_goal(
        &self,
        completed: &Self,
        conclusions: &[SyntaxProposition],
    ) -> Result<Self, ClickError> {
        if !Arc::ptr_eq(&self.context, &completed.context)
            || self.focused_branch_id() != completed.focused_branch_id()
            || !completed.focused_discharged()
        {
            return Err(
                self.step_error("completed application does not belong to this proposition goal")
            );
        }
        let body = completed.certificate_since(&self.checkpoint())?;
        let proposition = self
            .surface_goal()
            .cloned()
            .ok_or_else(|| self.step_error("completed application has no source goal"))?;
        let kernel = self
            .goal()
            .cloned()
            .ok_or_else(|| self.step_error("completed application has no kernel goal"))?;
        let mut lowered = self.lower_surface_proposition(&proposition, "retained application")?;
        if !crate::kernel::proof::propositions_are_alpha_equal(&lowered, &kernel) {
            // A bare spelling can still name a fact from an enclosing,
            // earlier state. This goal belongs to the current fixed-state
            // frontier; validate its actual source meaning before refusing
            // the stale recorded spelling. The exact judgment check remains.
            lowered =
                self.lower_surface_proposition_direct(&proposition, "retained application")?;
        }
        if !crate::kernel::proof::propositions_are_alpha_equal(&lowered, &kernel) {
            return Err(
                self.step_error("retained application source does not match its checked goal")
            );
        }
        let branch = self
            .focused_branch()
            .ok_or_else(|| self.step_error("application parent has no open branch"))?;
        let state = self
            .state
            .publish_checked_focused_transition(
                self.focused_obligation().cloned().unwrap(),
                self.facts().with_kernel_checked_fact(kernel.clone()),
                branch.state.execution.clone(),
                vec![kernel.clone()],
                vec![kernel],
            )
            .map_err(|_| self.step_error("application parent has no open goal"))?;
        let mut retained = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::step_child(
                &self.node,
                self.focused_branch_id(),
                Arc::new(ProofStep::Have {
                    name: None,
                    proposition,
                    proof: Box::new(body.clone()),
                }),
            ),
        };

        // The step reports its added facts in conclusion order, omitting any
        // the context already held, so one forward pass pairs each written
        // conclusion with the fact it produced.
        let mut added = completed.state.added_facts().iter().peekable();
        for conclusion in conclusions {
            let Some(fact) = added.peek() else {
                break;
            };
            let Ok(lowered) = self.lower_surface_proposition(conclusion, "retained application")
            else {
                continue;
            };
            if &lowered != *fact {
                continue;
            }
            added.next();
            if retained.facts().contains(&lowered) {
                continue;
            }
            let branch = retained
                .focused_branch()
                .ok_or_else(|| self.step_error("application parent has no open branch"))?;
            let state = retained
                .state
                .publish_checked_focused_transition(
                    retained.focused_obligation().cloned().unwrap(),
                    retained.facts().with_kernel_checked_fact(lowered.clone()),
                    branch.state.execution.clone(),
                    vec![lowered.clone()],
                    vec![lowered],
                )
                .map_err(|_| self.step_error("application parent has no open goal"))?;
            retained = Self {
                site: retained.site.clone(),
                context: retained.context.clone(),
                state,
                node: ProofNode::step_child(
                    &retained.node,
                    retained.focused_branch_id(),
                    Arc::new(ProofStep::Have {
                        name: None,
                        proposition: conclusion.clone(),
                        proof: Box::new(body.clone()),
                    }),
                ),
            };
        }
        Ok(retained)
    }
}

#[path = "../driver/scopes.rs"]
mod driver;
