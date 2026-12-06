use super::*;

impl Proof<'_> {
    /// Reuse the exact spelling recorded by the checked unfold step.
    pub(in crate::surface::proof) fn unfolded_predicate_equivalence(
        &self,
        equivalence: &Proposition,
    ) -> Option<&SyntaxProposition> {
        self.state()
            .locals()
            .checked_lowerings
            .recorded_surface(equivalence)
    }

    /// One selected definition application. The resulting equivalence is an
    /// ordinary fact about these arguments at this state, never a policy for
    /// interpreting later propositions.
    pub(super) fn apply_local_predicate_unfold(
        &self,
        target: &SyntaxProposition,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let definitions = match self.context.as_ref() {
            ProofContext::Pure(context) => context.spec_definitions,
            ProofContext::FixedState(context) => context.spec_definitions,
            ProofContext::Execution(context) => context.spec_definitions,
        };
        if let SyntaxProposition::PredicateCall { name, arguments } = target
            && definitions.predicates.get(name).is_none()
            && definitions.functions.get(name).is_some()
        {
            return self.apply_function_unfold(&ClickFunctionApplication {
                name: name.clone(),
                arguments: arguments.clone(),
            });
        }
        // `unfold(at(p, f(args)))` of a pure function: its defining
        // equation at that program point.
        if let SyntaxProposition::Value(SyntaxTerm::At {
            selector,
            expression,
        }) = target
            && let SyntaxTerm::Call { name, arguments } = expression.as_ref()
            && definitions.predicates.get(name).is_none()
            && definitions.functions.get(name).is_some()
        {
            return self.apply_function_unfold_at(
                &ClickFunctionApplication {
                    name: name.clone(),
                    arguments: arguments.clone(),
                },
                Some(selector),
            );
        }
        // A non-`Bool` application in proposition position is read as its
        // truth, `at(p, f(args) != 0)`; the unfolded application is the call.
        if let SyntaxProposition::At {
            selector,
            proposition,
        } = target
            && let SyntaxProposition::Comparison { left, .. } = proposition.as_ref()
            && let SyntaxTerm::Call { name, arguments } = left
            && definitions.predicates.get(name).is_none()
            && definitions.functions.get(name).is_some()
        {
            return self.apply_function_unfold_at(
                &ClickFunctionApplication {
                    name: name.clone(),
                    arguments: arguments.clone(),
                },
                Some(selector),
            );
        }
        if let SyntaxProposition::At {
            selector,
            proposition,
        } = target
            && let SyntaxProposition::PredicateCall { name, arguments } = proposition.as_ref()
            && definitions.predicates.get(name).is_none()
            && definitions.functions.get(name).is_some()
        {
            return self.apply_function_unfold_at(
                &ClickFunctionApplication {
                    name: name.clone(),
                    arguments: arguments.clone(),
                },
                Some(selector),
            );
        }
        let mut names = BTreeSet::new();
        crate::surface::validation::collect_called_predicates(target, &mut names);
        if names.is_empty() {
            return Err(self.step_error("unfold requires a defined predicate application"));
        }
        let names = names.into_iter().collect::<Vec<_>>();
        let selected = if matches!(target, SyntaxProposition::At { .. })
            && let Some(recorded) = self.execution().and_then(|execution| {
                execution
                    .presentation
                    .surface_propositions
                    .unique_kernel(target)
            })
            && self.facts().contains(recorded)
        {
            recorded.clone()
        } else {
            self.lower_surface_proposition_direct(target, "unfold application")?
        };
        let body_surface = self
            .unfold_predicate_surface(definitions.predicates, target, &names)
            .map_err(|message| self.step_error(message))?;
        let body = unfold_predicates_in_proposition(
            definitions,
            &names,
            &selected,
            self.facts().assumptions(),
        )
        .map_err(|message| self.step_error(message))?;
        let equivalence = Proposition::And(
            Box::new(Proposition::Implies(
                Box::new(selected.clone()),
                Box::new(body.clone()),
            )),
            Box::new(Proposition::Implies(
                Box::new(body.clone()),
                Box::new(selected.clone()),
            )),
        );
        let mut facts = self.facts().with_kernel_checked_fact(equivalence.clone());
        let mut added = vec![equivalence];
        if self.facts().contains_quantified_identity(&selected) {
            facts = facts.with_kernel_checked_fact(body.clone());
            added.push(body.clone());
        }
        let equivalence_surface = SyntaxProposition::And(
            Box::new(SyntaxProposition::Implies(
                Box::new(target.clone()),
                Box::new(body_surface.clone()),
            )),
            Box::new(SyntaxProposition::Implies(
                Box::new(body_surface.clone()),
                Box::new(target.clone()),
            )),
        );
        let mut locals = self.state().locals().clone();
        locals
            .checked_lowerings
            .record_lowering(target, &selected)?;
        locals
            .checked_lowerings
            .record_lowering(&body_surface, &body)?;
        locals
            .checked_lowerings
            .record_lowering(&equivalence_surface, &added[0])?;
        let mut execution = self.execution().cloned();
        if let Some(execution) = &mut execution {
            execution
                .presentation
                .surface_propositions
                .record_lowering(&equivalence_surface, &added[0])?;
            execution
                .presentation
                .surface_propositions
                .record_lowering(&body_surface, &body)?;
        }
        let mut state = self.refined_branch_state(facts);
        if let Some(execution) = execution {
            state.execution = Some(Arc::new(execution));
        }
        let branch = self
            .focused_branch()
            .ok_or_else(|| self.step_error("unfold requires an open goal"))?
            .with_state(state);
        Ok(CheckedFocusedTransition {
            locals,
            branch: Some(branch),
            added_facts: added.clone(),
            checked_facts: added,
        })
    }
}
