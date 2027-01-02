use super::*;

use crate::surface::proof::smart_closures::CitedPremise;

pub(in crate::surface::proof) struct PredicateExpansion {
    pub(in crate::surface::proof) body: CitedPremise,
    pub(in crate::surface::proof) fold: CitedPremise,
}

impl Proof<'_> {
    /// One selected definition application. The resulting equivalence is an
    /// ordinary fact about these arguments at this state, never a policy for
    /// interpreting later propositions.
    pub(super) fn apply_definition(
        &self,
        target: &SyntaxProposition,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let definitions = self.predicate_definitions();
        let (selector, operand) = match target {
            SyntaxProposition::At {
                selector,
                proposition,
            } => (Some(selector), proposition.as_ref()),
            _ => (None, target),
        };
        let term = match operand {
            SyntaxProposition::Value(SyntaxTerm::At {
                selector,
                expression,
            }) => Some((Some(selector), expression.as_ref())),
            SyntaxProposition::Value(expression) if selector.is_some() => {
                Some((selector, expression))
            }
            _ => None,
        };
        let call = match operand {
            SyntaxProposition::PredicateCall { name, arguments } => {
                Some((selector, name, arguments))
            }
            _ => match term {
                Some((selector, SyntaxTerm::Call { name, arguments })) => {
                    Some((selector, name, arguments))
                }
                _ => None,
            },
        };
        if let Some((selector, name, arguments)) = call
            && definitions.predicates.get(name).is_none()
            && definitions.functions.get(name).is_some()
        {
            return self
                .apply_function_definition_at(
                    &ClickFunctionApplication {
                        name: name.clone(),
                        arguments: arguments.clone(),
                    },
                    selector,
                )
                .map(|(transition, _)| transition);
        }
        if !matches!(operand, SyntaxProposition::PredicateCall { .. }) {
            return Err(
                self.step_error("reveal requires one defined function or predicate application")
            );
        }
        let selected = self.lower_surface_proposition(target, "reveal application")?;
        self.reveal_selected_predicate(target, &selected)
            .map(|(transition, _)| transition)
    }

    pub(super) fn predicate_definitions(&self) -> SpecDefinitions<'_> {
        match self.context.as_ref() {
            ProofContext::Pure(context) => context.spec_definitions,
            ProofContext::FixedState(context) => context.spec_definitions,
            ProofContext::Execution(context) => context.spec_definitions,
        }
    }

    pub(super) fn reveal_selected_predicate(
        &self,
        target: &SyntaxProposition,
        selected: &Proposition,
    ) -> Result<(CheckedFocusedTransition, PredicateExpansion), ClickError> {
        let definitions = self.predicate_definitions();
        let operand = match target {
            SyntaxProposition::At { proposition, .. } => proposition.as_ref(),
            _ => target,
        };
        let SyntaxProposition::PredicateCall { name, arguments } = operand else {
            return Err(self.step_error("expected a predicate application"));
        };
        let body_surface = self
            .unfold_predicate_surface(definitions.predicates, target, std::slice::from_ref(name))
            .map_err(|message| self.step_error(message))?;
        let body = reveal_predicate_application(
            definitions,
            name,
            arguments,
            selected,
            self.facts().assumptions(),
        )
        .map_err(|message| self.step_error(message))?;
        let fold = CitedPremise {
            kernel: Proposition::Implies(Box::new(body.clone()), Box::new(selected.clone())),
            spelling: SyntaxProposition::Implies(
                Box::new(body_surface.clone()),
                Box::new(target.clone()),
            ),
        };
        let equivalence = Proposition::And(
            Box::new(Proposition::Implies(
                Box::new(selected.clone()),
                Box::new(body.clone()),
            )),
            Box::new(fold.kernel.clone()),
        );
        let mut facts = self.facts().with_kernel_checked_fact(equivalence.clone());
        let mut added = vec![equivalence];
        if self.facts().contains_quantified_identity(selected) {
            facts = facts.with_kernel_checked_fact(body.clone());
            added.push(body.clone());
        }
        let equivalence_surface = SyntaxProposition::And(
            Box::new(SyntaxProposition::Implies(
                Box::new(target.clone()),
                Box::new(body_surface.clone()),
            )),
            Box::new(fold.spelling.clone()),
        );
        let mut locals = self.state().locals().clone();
        locals.checked_lowerings.record_lowering(target, selected)?;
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
            .ok_or_else(|| self.step_error("reveal requires an open goal"))?
            .with_state(state);
        let transition = CheckedFocusedTransition {
            locals,
            branch: Some(branch),
            added_facts: added.clone(),
            checked_facts: added,
        };
        Ok((
            transition,
            PredicateExpansion {
                body: CitedPremise {
                    kernel: body,
                    spelling: body_surface,
                },
                fold,
            },
        ))
    }
}
