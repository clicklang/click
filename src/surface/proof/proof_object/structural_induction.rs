//! Structural hypotheses follow the checked declaration and ordinary match scopes.
use super::*;
use crate::surface::proof::pure_theorems::{
    PureStructuralInductionApplication, structural_induction_hypothesis_substitution,
};

impl<'a> Proof<'a> {
    pub(in crate::surface::proof) fn uses_structural_induction(&self) -> bool {
        matches!(self.context.as_ref(), ProofContext::Pure(context)
            if context.induction_setup.as_ref().is_some_and(|setup| setup.structural_parameters.is_some()))
    }

    pub(in crate::surface::proof) fn structural_induction_setup(
        &self,
    ) -> Option<&PureStructuralInductionBranchSetup> {
        self.state().locals().structural_induction_setup.as_deref()
    }

    pub(in crate::surface::proof) fn restore_induction_scope_from(&self, parent: &Self) -> Self {
        let mut locals = self.state().locals().clone();
        locals.induction_active = parent.state().locals().induction_active;
        locals.structural_induction_setup =
            parent.state().locals().structural_induction_setup.clone();
        self.with_kernel_state(self.state.with_locals(locals))
    }

    /// Instantiates the selected theorem at one of this case's immediate
    /// recursive fields. Argument lowering reads the current lexical locals;
    /// a name rebound to a different value cannot acquire the old field's IH.
    pub(in crate::surface::proof) fn structural_induction_instance(
        &self,
        hypothesis: &str,
        arguments: &[SyntaxTerm],
    ) -> Result<PureStructuralInductionApplication, ClickError> {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            return Err(self.step_error("induction application requires a pure theorem proof"));
        };
        let setup = context
            .induction_setup
            .as_ref()
            .filter(|_| self.state().locals().induction_active)
            .ok_or_else(|| self.step_error("induction hypothesis is not active"))?;
        let parameters = setup
            .structural_parameters
            .as_ref()
            .ok_or_else(|| self.step_error("structural induction hypothesis is not active"))?;
        let case = self.structural_induction_setup().ok_or_else(|| {
            self.step_error(
                "structural induction hypothesis expects an immediate recursive field from a match",
            )
        })?;
        if hypothesis != setup.hypothesis || hypothesis != case.hypothesis {
            return Err(self.step_error(format!("unknown induction hypothesis `{hypothesis}`")));
        }
        let argument = super::super::pure_theorems::structural_induction_descent_argument(
            case.parameter_index,
            arguments,
        )
        .ok_or_else(|| {
            self.step_error("structural induction hypothesis expects an immediate recursive field")
        })?;
        let name =
            super::super::pure_theorems::induction_argument_name(argument).ok_or_else(|| {
                self.step_error(
                    "structural induction hypothesis expects an immediate recursive field",
                )
            })?;
        let expected = case.algebraic_values.get(name).ok_or_else(|| {
            self.step_error("structural induction hypothesis expects an immediate recursive field")
        })?;
        let actual = self.capture_pure_algebraic_value(argument)?;
        if actual.algebraic_type != expected.algebraic_type
            || !matches!((&actual.node, &expected.node),
            (crate::kernel::AlgebraicTermNode::Variable(actual), crate::kernel::SpecAlgebraicExpressionNode::Variable(expected)) if actual == expected)
        {
            return Err(self.step_error(
                "structural induction hypothesis expects the original immediate recursive field",
            ));
        }
        let substitution = structural_induction_hypothesis_substitution(
            parameters,
            &setup.parameter,
            hypothesis,
            arguments,
        )?;
        // The hypothesis is the theorem's own statement at these arguments:
        // its clauses are lowered with the substituted parameters bound to
        // the arguments' values here, every other parameter to its own.
        let arguments = parameters
            .iter()
            .filter_map(|parameter| {
                substitution
                    .get(parameter.name())
                    .map(|argument| (parameter, argument))
            })
            .map(|(parameter, argument)| {
                Ok((
                    parameter,
                    self.substitute_fixed_state_locals_in_expression(argument)?,
                ))
            })
            .collect::<Result<Vec<_>, ClickError>>()?;
        let theorem = &context.theorem_context;
        let state = ExecutionState::at_point(&theorem.point);
        let recorded_states = RecordedStates::new();
        let referenced = arguments
            .iter()
            .flat_map(|(_, argument)| contract_expression_referenced_names(argument))
            .collect::<BTreeSet<_>>();
        let local_algebraic_values = referenced
            .iter()
            .filter_map(|name| {
                self.known_algebraic_value(name)
                    .or_else(|| case.algebraic_values.get(name))
                    .cloned()
                    .map(|value| (name.clone(), value))
            })
            .collect();
        let mut local_integer_values = theorem.integer_values.clone();
        let proof_integer_values = self.local_integer_values();
        for name in &referenced {
            if let Some(value) = proof_integer_values.get(name) {
                local_integer_values =
                    local_integer_values.with_inserted(name.clone(), value.clone());
            }
        }
        let (bound_values, bound_arrays, algebraic_values, bound_integers) =
            crate::surface::proof::theorem_application::theorem_argument_bindings(
                &setup.theorem_name,
                &setup.generic_pointer_parameters,
                arguments
                    .iter()
                    .map(|(parameter, argument)| (*parameter, argument)),
                &TheoremApplicationContext {
                    parameters: ParameterBinding::default(),
                    values: &theorem.values,
                    array_refs: &theorem.array_refs,
                    algebraic_values: &local_algebraic_values,
                    pre_state: &state,
                    post_state: &state,
                    result: None,
                    recorded_states: &recorded_states,
                    integer_values: &local_integer_values,
                    pointer_element_widths: BTreeMap::new(),
                },
                self.facts().assumptions(),
                context.spec_definitions,
            )
            .map_err(|message| self.step_error(message))?;
        let mut values = theorem.values.clone();
        for (name, value) in bound_values.into_retained() {
            values.insert_retained(name, value);
        }
        let mut array_refs = theorem.array_refs.clone();
        array_refs.extend(bound_arrays);
        let mut integer_values = theorem.integer_values.clone();
        for (name, value) in bound_integers.iter() {
            integer_values = integer_values.with_inserted(name.clone(), value.clone());
        }
        let lower = |proposition: &SyntaxProposition, description: &str| {
            super::super::pure_theorems::lower_pure_theorem_proposition_recording_introductions(
                context.claim_label.printed(),
                proposition,
                self.facts().assumptions(),
                ContractEnvironment::new(&values, &array_refs)
                    .with_click_parameter_types(&theorem.native_parameter_types),
                &algebraic_values,
                &integer_values,
                &PersistentBinderMap::default(),
                &theorem.point,
                context.spec_definitions,
            )
            .map(|(proposition, _)| proposition)
            .map_err(|message| self.step_error(format!("could not lower {description}: {message}")))
        };
        // The written instance spells each premise for diagnostics only.
        let mut kernel_premises = Vec::new();
        let mut surface_premises = Vec::new();
        for requirement in &setup.surface_requires {
            let premise = lower(requirement, "structural induction premise")?;
            if !kernel_premises.contains(&premise) {
                kernel_premises.push(premise);
                surface_premises.push(
                    substitute_click_proposition(requirement, &substitution)
                        .map_err(ClickError::new)?,
                );
            }
        }
        let conclusion = lower(&setup.surface_goal, "structural induction conclusion")?;
        let implication = kernel_premises
            .iter()
            .rev()
            .fold(conclusion.clone(), |body, premise| {
                let body = crate::kernel::stated_loadable_span_guards(premise)
                    .into_iter()
                    .rev()
                    .fold(body, |body, guard| {
                        Proposition::Implies(Box::new(guard), Box::new(body))
                    });
                Proposition::Implies(Box::new(premise.clone()), Box::new(body))
            });
        Ok(PureStructuralInductionApplication {
            kernel_premises,
            surface_premises,
            implication,
            conclusion,
        })
    }

    /// The ordinary match's checked constructor equation specializes the
    /// original theorem requirements without replaying the proof prefix.
    pub(in crate::surface::proof) fn structural_case_equality(
        &self,
        source: &SyntaxTerm,
        arm: &ProofInductionArm,
    ) -> SyntaxProposition {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            unreachable!()
        };
        let setup = context
            .induction_setup
            .as_ref()
            .expect("structural declaration");
        let parameter = setup
            .structural_parameters
            .as_ref()
            .expect("structural parameters")
            .iter()
            .find(|p| p.name() == setup.parameter)
            .expect("checked parameter");
        let ClickType::Algebraic(algebraic_type) = parameter.click_type() else {
            unreachable!()
        };
        let constructor = SyntaxTerm::AlgebraicConstructor {
            algebraic_type: algebraic_type.clone(),
            variant: arm.variant.clone(),
            arguments: arm
                .bindings
                .iter()
                .map(|name| SyntaxTerm::Binding(name.clone()))
                .collect(),
        };
        SyntaxProposition::Comparison {
            left: source.clone(),
            operator: ComparisonOperator::Equal,
            right: constructor,
        }
    }

    /// Preserve constructor-specific goals inside the arm and return to the
    /// original scrutinee spelling before running a shared continuation.
    pub(in crate::surface::proof) fn refine_structural_case_goal(
        &self,
        source: &SyntaxTerm,
        arm: &ProofInductionArm,
        reverse: bool,
    ) -> Result<Self, ClickError> {
        if self
            .goal()
            .is_none_or(|goal| matches!(normalize_proposition(goal), NormalizedProposition::True))
        {
            return Ok(self.clone());
        }
        let mut equality = self.structural_case_equality(source, arm);
        if reverse && let SyntaxProposition::Comparison { left, right, .. } = &mut equality {
            std::mem::swap(left, right);
        }
        if self
            .surface_goal()
            .and_then(|goal| rewrite_click_proposition_by_surface_equality(goal, &equality))
            .is_none()
        {
            return Ok(self.clone());
        }
        let mut transition = self.apply_pure_rewrite(&equality)?;
        transition.clear_existential_projection();
        let state = self.publish_checked_transition(transition)?;
        let mut proof = self.with_kernel_state(state);
        if reverse {
            // Expansion moves the shared continuation into each arm. Retain
            // this already checked rewrite so replay reaches that same goal.
            proof.node = ProofNode::step_child(
                &self.node,
                self.focused_branch_id(),
                Arc::new(ProofStep::Rewrite(equality)),
            );
        }
        Ok(proof)
    }

    /// Constructor coverage and fresh field identities come from the ordinary
    /// kernel match. Publish only the IH instances for this written arm's
    /// immediate fields, at the theorem's fixed remaining parameters.
    pub(in crate::surface::proof) fn enter_structural_induction_case(
        &self,
        source: &SyntaxTerm,
        arm: &ProofInductionArm,
    ) -> Result<Self, ClickError> {
        let ProofContext::Pure(context) = self.context.as_ref() else {
            return Ok(self.clone());
        };
        let setup = context
            .induction_setup
            .as_ref()
            .expect("selected structural declaration");
        let parameters = setup
            .structural_parameters
            .as_ref()
            .expect("structural parameters");
        let parameter_index = parameters
            .iter()
            .position(|p| p.name() == setup.parameter)
            .expect("checked parameter");
        let root = setup
            .structural_root
            .as_ref()
            .expect("checked structural parameter");
        let mut algebraic_values = BTreeMap::new();
        for name in &arm.bindings {
            if let Some(value) = self.local_algebraic_values().get(name)
                && value.algebraic_type == root.algebraic_type
            {
                algebraic_values.insert(name.clone(), value.clone());
            }
        }
        let recursive_bindings = algebraic_values.keys().cloned().collect::<Vec<_>>();
        let mut locals = self.state().locals().clone();
        locals.structural_induction_setup = Some(Arc::new(PureStructuralInductionBranchSetup {
            hypothesis: setup.hypothesis.clone(),
            parameter_index,
            algebraic_values: algebraic_values.into_iter().collect(),
        }));
        let entered = self.with_kernel_state(self.state.with_locals(locals));
        let mut facts = entered.facts().clone();
        let mut added = Vec::new();
        let equality = entered.structural_case_equality(source, arm);
        for requirement in &setup.surface_requires {
            if let Some(specialized) =
                rewrite_click_proposition_by_surface_equality(requirement, &equality)
            {
                let premise = entered
                    .lower_surface_proposition(&specialized, "constructor theorem requirement")?;
                facts = facts.with_kernel_checked_fact(premise.clone());
                added.push(premise);
            }
        }
        for name in recursive_bindings {
            let instance = entered
                .structural_induction_instance(&setup.hypothesis, &[SyntaxTerm::Binding(name)])?;
            facts = facts.with_kernel_checked_fact(instance.implication.clone());
            added.push(instance.implication);
        }
        let transition = entered.checked_fact_transition(
            entered.state().locals().clone(),
            facts,
            false,
            added.clone(),
            added,
        );
        let state = entered.publish_checked_transition(transition)?;
        Ok(entered.with_kernel_state(state))
    }
}
