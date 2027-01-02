//! Contextual Surface Click lowering for checked proof operations.

use super::fixed_state_proofs::lower_fixed_state_proposition_with_proof_locals_recording_introductions;
use super::pure_theorems::{
    lower_pure_theorem_proposition_for_proof,
    lower_pure_theorem_proposition_recording_introductions,
};
use super::*;

/// Apply one written negation to a proposition already read in this scope.
/// As in the kernel's `wrap_spec_negation_path`, only a condition changes
/// polarity. In particular, a second explicit negation stays explicit.
pub(super) fn lowered_negation(fact: Proposition) -> Proposition {
    match fact {
        Proposition::ConditionIs(condition, value) => Proposition::condition_is(condition, !value),
        other => Proposition::Not(Box::new(other)),
    }
}

pub(super) fn promote_integer_expression(
    expression: &SyntaxTerm,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    surface_bindings: &PersistentBinderMap<SyntaxTerm>,
) -> SyntaxTerm {
    match expression {
        SyntaxTerm::MachineContext(ty, value) => SyntaxTerm::MachineContext(
            *ty,
            Box::new(promote_integer_expression(
                value,
                integer_values,
                surface_bindings,
            )),
        ),
        SyntaxTerm::IntegerContext(value) => SyntaxTerm::IntegerContext(Box::new(
            promote_integer_expression(value, integer_values, surface_bindings),
        )),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) if integer_values.get(name).is_some() && surface_bindings.get(name).is_none() => {
            SyntaxTerm::Binding(name.clone())
        }
        SyntaxTerm::Negate(inner) => SyntaxTerm::Negate(Box::new(promote_integer_expression(
            inner,
            integer_values,
            surface_bindings,
        ))),
        SyntaxTerm::Add(left, right) => SyntaxTerm::Add(
            Box::new(promote_integer_expression(
                left,
                integer_values,
                surface_bindings,
            )),
            Box::new(promote_integer_expression(
                right,
                integer_values,
                surface_bindings,
            )),
        ),
        SyntaxTerm::Subtract(left, right) => SyntaxTerm::Subtract(
            Box::new(promote_integer_expression(
                left,
                integer_values,
                surface_bindings,
            )),
            Box::new(promote_integer_expression(
                right,
                integer_values,
                surface_bindings,
            )),
        ),
        SyntaxTerm::Multiply(left, right) => SyntaxTerm::Multiply(
            Box::new(promote_integer_expression(
                left,
                integer_values,
                surface_bindings,
            )),
            Box::new(promote_integer_expression(
                right,
                integer_values,
                surface_bindings,
            )),
        ),
        SyntaxTerm::Call { name, arguments } => SyntaxTerm::Call {
            name: name.clone(),
            arguments: arguments.with_values(
                arguments
                    .iter()
                    .map(|argument| {
                        promote_integer_expression(argument, integer_values, surface_bindings)
                    })
                    .collect(),
            ),
        },
        SyntaxTerm::Old(inner) => SyntaxTerm::Old(Box::new(promote_integer_expression(
            inner,
            integer_values,
            surface_bindings,
        ))),
        SyntaxTerm::At {
            selector,
            expression,
        } => SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(promote_integer_expression(
                expression,
                integer_values,
                surface_bindings,
            )),
        },
        _ => expression.clone(),
    }
}

/// The first C local a proposition reads that the execution frontier has
/// declared but not yet assigned.
///
/// Such a local has no value at this frontier, so its place evaluation
/// produces no path and the kernel reports a path count. The local's own name
/// is what a reader needs: the proof is standing before the statement that
/// gives it a value.
pub(in crate::surface::proof) fn unassigned_local_read_by(
    proposition: &SyntaxProposition,
    state: &crate::kernel::ExecutionState,
) -> Option<String> {
    let mut names = BTreeSet::new();
    collect_click_proposition_referenced_names(proposition, &mut names);
    names
        .into_iter()
        .find(|name| state.locals().is_uninitialized_object(name))
}

pub(super) fn promote_integer_comparison(
    surface: &SyntaxProposition,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    surface_bindings: &PersistentBinderMap<SyntaxTerm>,
) -> SyntaxProposition {
    match surface {
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => SyntaxProposition::Comparison {
            left: promote_integer_expression(left, integer_values, surface_bindings),
            operator: *operator,
            right: promote_integer_expression(right, integer_values, surface_bindings),
        },
        SyntaxProposition::And(left, right) => SyntaxProposition::And(
            Box::new(promote_integer_comparison(
                left,
                integer_values,
                surface_bindings,
            )),
            Box::new(promote_integer_comparison(
                right,
                integer_values,
                surface_bindings,
            )),
        ),
        SyntaxProposition::Or(left, right) => SyntaxProposition::Or(
            Box::new(promote_integer_comparison(
                left,
                integer_values,
                surface_bindings,
            )),
            Box::new(promote_integer_comparison(
                right,
                integer_values,
                surface_bindings,
            )),
        ),
        SyntaxProposition::Implies(left, right) => SyntaxProposition::Implies(
            Box::new(promote_integer_comparison(
                left,
                integer_values,
                surface_bindings,
            )),
            Box::new(promote_integer_comparison(
                right,
                integer_values,
                surface_bindings,
            )),
        ),
        SyntaxProposition::Not(body) => SyntaxProposition::Not(Box::new(
            promote_integer_comparison(body, integer_values, surface_bindings),
        )),
        SyntaxProposition::At {
            selector,
            proposition,
        } => SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(promote_integer_comparison(
                proposition,
                integer_values,
                surface_bindings,
            )),
        },
        _ => surface.clone(),
    }
}

fn integer_values_for_surface_proposition(
    proposition: &SyntaxProposition,
    theorem_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    local_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
) -> PersistentBinderMap<crate::kernel::SpecIntegerExpression> {
    let mut referenced = BinderSet::new();
    collect_click_proposition_referenced_binders(proposition, &mut referenced);
    let mut values = PersistentBinderMap::default();
    for name in referenced {
        if let Some(value) = local_values
            .get(&name)
            .or_else(|| theorem_values.get(&name))
        {
            values = values.with_inserted(name, value.clone());
        }
    }
    values
}

fn algebraic_values_for_surface_proposition(
    proposition: &SyntaxProposition,
    theorem_values: &PersistentBinderMap<crate::kernel::SpecAlgebraicExpression>,
    local_values: &PersistentBinderMap<crate::kernel::SpecAlgebraicExpression>,
) -> PersistentBinderMap<crate::kernel::SpecAlgebraicExpression> {
    // Generated binders are selected with written ones: an `intro` of a
    // raised quantifier binds its typed generated name as a proof local.
    let mut referenced = BinderSet::new();
    collect_click_proposition_referenced_binders(proposition, &mut referenced);
    referenced
        .into_iter()
        .filter_map(|name| {
            local_values
                .get(&name)
                .or_else(|| theorem_values.get(&name))
                .cloned()
                .map(|value| (name, value))
        })
        .collect()
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::surface) enum PropositionLoweringMode {
    #[default]
    Ordinary,
    /// Match a selected conjunct without publishing evaluation evidence.
    ConjunctLabel,
    /// A branch join whose arms checked the stated interface.
    AssumedInterface,
    /// Keep the operands of an explicit Integer equality in their original types.
    Rewrite,
}

/// Lexical scope and execution bindings are selected together. The
/// entered frontier can borrow a temporary state, so use the site inside
/// the operation that selected it.
#[derive(Clone, Copy)]
struct ExecutionSite<'p> {
    scope: Option<ClauseScope<'p>>,
    parameters: ParameterBinding<'p>,
    frame: FixedStateFrame<'p>,
    definitions: SpecDefinitions<'p>,
    frontier: Option<&'p ExecutionState>,
}

/// A clause bound in a lexical proof scope. Captures stay fixed, but the
/// specification's program reads, entry state, result, points and access
/// requirements belong to each particular instantiation.
pub(super) struct ExecutionClause {
    template: crate::surface::lowering::StatementClause,
    algebraic: PersistentBinderMap<SpecAlgebraicExpression>,
    integers: PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    locals: PersistentBinderMap<crate::kernel::SpecExpression>,
}

impl ExecutionClause {
    fn bind(
        proof: &Proof<'_>,
        surface: &SyntaxProposition,
        site: ExecutionSite<'_>,
        arguments: &[(SurfaceBinder, crate::kernel::StoredProgramValue)],
    ) -> Result<Self, ClickError> {
        let (surface, mut locals) = proof.bind_fixed_state_locals_in_proposition(surface)?;
        for (slot, value) in arguments {
            locals.insert(
                slot.clone(),
                crate::kernel::SpecExpression::Value(value.clone()),
            );
        }
        let algebraic = algebraic_values_for_surface_proposition(
            &surface,
            &Default::default(),
            proof.local_algebraic_values(),
        );
        let integers = proof.local_integer_values();
        let template = crate::surface::lowering::StatementClause::at_site(surface, |source| {
            site.scope.map(|scope| {
                crate::surface::lowering::elaborate_proof_clause(
                    source,
                    scope.function,
                    scope.bindings,
                    &integers,
                    &algebraic,
                    &locals,
                    site.frame.result.is_some(),
                    Some(site.frame.recorded_states),
                    site.frontier.map(|_| site.frame.state),
                    site.definitions,
                )
            })
        });
        Ok(Self {
            template,
            algebraic,
            integers,
            locals,
        })
    }

    fn instantiate(
        &self,
        proof: &Proof<'_>,
        parameters: ParameterBinding<'_>,
        frame: FixedStateFrame<'_>,
        definitions: SpecDefinitions<'_>,
        mode: PropositionLoweringMode,
    ) -> Result<(Proposition, crate::kernel::LoweringIntroductions), String> {
        lower_fixed_state_proposition_with_proof_locals_recording_introductions(
            self.template.as_clause(),
            proof.facts().assumptions(),
            parameters,
            frame,
            &self.algebraic,
            &self.integers,
            &self.locals,
            definitions,
            mode,
        )
    }

    /// The candidate and its lexical proof bindings are the same on
    /// every exit of this join. Each exit supplies its own memory and facts.
    pub(super) fn at_loop_exit(&self, exit: &Proof<'_>) -> Result<Proposition, ClickError> {
        let ProofContext::FixedState(context) = exit.context.as_ref() else {
            return Err(exit.step_error("loop export requires a fixed exit state"));
        };
        self.instantiate(
            exit,
            context.parameter_binding,
            exit.fixed_state_frame(context),
            context.spec_definitions,
            PropositionLoweringMode::Ordinary,
        )
        .map(|(goal, _)| goal)
        .map_err(|message| {
            exit.step_error(format!("could not lower written loop exit fact: {message}"))
        })
    }
}

/// One lexical body for a finite table. A proved constant guard allows
/// the row to state just the conclusion. Bind each form only on first use.
pub(super) struct FiniteTable {
    names: Vec<SurfaceBinder>,
    body: SyntaxProposition,
    full: Option<BoundRow>,
    conclusion: Option<BoundRow>,
}

struct BoundRow {
    clause: ExecutionClause,
    slots: Vec<SurfaceBinder>,
}

pub(super) enum FiniteCase<'t> {
    Pure(Proposition),
    AtState(&'t ExecutionClause),
}

impl FiniteTable {
    pub(super) fn new(names: Vec<SurfaceBinder>, body: SyntaxProposition) -> Self {
        Self {
            names,
            body,
            full: None,
            conclusion: None,
        }
    }

    pub(super) fn case<'t>(
        &'t mut self,
        proof: &Proof<'_>,
        instance: Proposition,
        values: &[crate::kernel::StoredProgramValue],
    ) -> Result<Option<(SyntaxProposition, FiniteCase<'t>)>, ClickError> {
        if self.names.len() != values.len() {
            return Ok(None);
        }
        let (kernel, body, row) = match (instance, &self.body) {
            (Proposition::Implies(guard, body), SyntaxProposition::Implies(_, conclusion))
                if matches!(normalize_proposition(&guard), NormalizedProposition::True) =>
            {
                (*body, conclusion.as_ref(), &mut self.conclusion)
            }
            (kernel, body) => (kernel, body, &mut self.full),
        };
        // The literal instance is for the certificate. Checking uses
        // either the kernel substitution or the bound execution body.
        let written: BTreeMap<_, _> = self
            .names
            .iter()
            .cloned()
            .zip(values.iter().map(|value| {
                SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone()))
            }))
            .collect();
        let Ok(spelling) = substitute_click_proposition(body, &written) else {
            return Ok(None);
        };
        if matches!(proof.context.as_ref(), ProofContext::Pure(_)) {
            return Ok(Some((spelling, FiniteCase::Pure(kernel))));
        }

        // Each concrete index may select a different version of a cell.
        // Fresh slots cannot capture a proof local shadowed by a binder.
        let row = if let Some(row) = row {
            for (slot, value) in row.slots.iter().zip(values) {
                row.clause.locals.insert(
                    slot.clone(),
                    crate::kernel::SpecExpression::Value(value.clone()),
                );
            }
            row
        } else {
            let slots: Vec<_> = self.names.iter().map(|_| SurfaceBinder::fresh()).collect();
            let bindings: BTreeMap<_, _> = self
                .names
                .iter()
                .cloned()
                .zip(slots.iter().map(|slot| slot.reference()))
                .collect();
            let Ok(source) = substitute_click_proposition(body, &bindings) else {
                return Ok(None);
            };
            let arguments: Vec<_> = slots.iter().cloned().zip(values.iter().cloned()).collect();
            let clause = proof.with_execution_site(|site| {
                ExecutionClause::bind(proof, &source, site, &arguments)
            })?;
            row.insert(BoundRow { slots, clause })
        };
        Ok(Some((spelling, FiniteCase::AtState(&row.clause))))
    }
}

impl ExecutionClause {
    /// The proof can acquire evidence between attempts. Evaluate reads and
    /// obligations with the parent that will own this row's proof.
    pub(super) fn begin_enumerated_have<'a>(
        &self,
        proof: &Proof<'a>,
        spelling: &SyntaxProposition,
    ) -> Result<ProofScope<'a>, ClickError> {
        proof.with_execution_site(|site| {
            let (kernel, introductions) = self
                .instantiate(
                    proof,
                    site.parameters,
                    site.frame,
                    site.definitions,
                    PropositionLoweringMode::Ordinary,
                )
                .map_err(|message| {
                    proof.step_error(format!("could not instantiate enumeration row: {message}"))
                })?;
            let presentation = super::smart_closures::observed_native_arithmetic(&kernel, spelling);
            proof.begin_lowered_have(presentation, kernel, Some(introductions))
        })
    }
}

impl<'a> Proof<'a> {
    /// A failed C assertion reports the impossible false branch. Read
    /// the entire positive condition at the instruction's input. A single
    /// true path could select only one arm of a disjunction.
    pub(in crate::surface::proof) fn prepare_assertion(
        &self,
        condition: &ProgramExpression,
    ) -> Option<(
        SyntaxProposition,
        crate::surface::proof::smart_closures::RequirementLowering,
    )> {
        let spelling =
            crate::surface::proof::smart_closures::asserted_condition_proposition(condition);
        // Reading the positive condition must not silently transfer its
        // own access or arithmetic debts to an enclosing statement probe.
        let goal = super::execution_planning::without_open_obligation_probe(|| {
            self.lower_surface_goal_recording_introductions(&spelling, "asserted condition")
        })
        .ok()?;
        Some((spelling, goal))
    }

    pub(super) fn bind_loop_export(
        &self,
        surface: &SyntaxProposition,
    ) -> Result<ExecutionClause, ClickError> {
        if !matches!(self.context.as_ref(), ProofContext::FixedState(_)) {
            return Err(self.step_error("loop export requires a fixed exit state"));
        }
        self.with_execution_site(|site| ExecutionClause::bind(self, surface, site, &[]))
    }

    /// A written goal and a written premise use the same state selection.
    /// Only a premise may use the named-fact shortcut in its caller.
    fn read_execution_clause(
        &self,
        surface: &SyntaxProposition,
        description: &str,
        mode: PropositionLoweringMode,
    ) -> Result<(Proposition, crate::kernel::LoweringIntroductions), ClickError> {
        self.with_execution_site(|site| {
            #[cfg(test)]
            if site.frontier.is_some() {
                FRONTIER_LOWERINGS.with(|count| count.set(count.get() + 1));
            }
            let clause = ExecutionClause::bind(self, surface, site, &[])?;
            clause.instantiate(self, site.parameters, site.frame, site.definitions, mode)
                .map_err(|message| {
                    if let Some(state) = site.frontier {
                        let surface = clause.template.source();
            if let Some(local) = unassigned_local_read_by(surface, state) {
                    return self.step_error(format!(
                                "could not lower {description}: local `{local}` has no value at this \
                                 frontier; the execution has not run its assignment yet"
                            ));
                }
                if let Some(refusal) =
                    crate::surface::diagnostics::describe_consumed_instance_field_read(
                        surface,
                        state,
                        false,
                        site.frame.recorded_states.scope_names(),
                    )
                {
                    return self.step_error(format!("could not lower {description}: {refusal}"));
                }
                        }
                    self.step_error(format!("could not lower {description}: {message}"))
                })
        })
    }

    fn with_execution_site<T>(
        &self,
        run: impl FnOnce(ExecutionSite<'_>) -> Result<T, ClickError>,
    ) -> Result<T, ClickError> {
        let context = match self.context.as_ref() {
            ProofContext::FixedState(context) => {
                return run(ExecutionSite {
                    scope: context.clause_scope,
                    parameters: context.parameter_binding,
                    frame: self.fixed_state_frame(context),
                    definitions: context.spec_definitions,
                    frontier: None,
                });
            }
            ProofContext::Execution(context) => context,
            ProofContext::Pure(_) => unreachable!("pure proof has its own binding rules"),
        };
        if let Some(view) = self.outcome_fixed_state_view() {
            // A returned state no longer has the body's local bindings.
            return run(ExecutionSite {
                scope: Some(ClauseScope {
                    function: context.parsed_function,
                    bindings: context.parsed_function.parameter_scope(),
                }),
                parameters: view.parameter_binding,
                frame: view.fixed_state,
                definitions: view.spec_definitions,
                frontier: None,
            });
        }
        let execution = self.execution().ok_or_else(|| {
            self.step_error("execution proposition proof lost its semantic frontier")
        })?;
        let state = context.entered_state(execution);
        let state = state.as_ref();
        let mut frame = FixedStateFrame::new(
            context.old_reference_state(&execution.core.frontier, state),
            state,
            None,
            &execution.presentation.recorded_states,
        );
        if let Some(value) = super::proof_object::frontier_returned_value(&execution.core.frontier)
        {
            frame = frame.with_retained_result(value);
        }
        let scope = ClauseScope {
            function: context.parsed_function,
            bindings: context
                .constants
                .source_layout
                .site(execution.core.frontier.next_statement_index)
                .map_or_else(
                    || context.parsed_function.body_end_scope(),
                    |site| site.scope(),
                ),
        };
        run(ExecutionSite {
            scope: Some(scope),
            parameters: context.parameter_binding(),
            frame,
            definitions: context.spec_definitions,
            frontier: Some(&execution.core.state),
        })
    }

    /// `resource`, a proof script's resource clause, with each plain range
    /// typed where the proof states it, from the same declarations a proof
    /// proposition there elaborates against.
    pub(in crate::surface::proof) fn typed_proof_resource(
        &self,
        resource: &ResourceClause,
    ) -> ResourceClause {
        let mut resource = resource.clone();
        match self.context.as_ref() {
            ProofContext::Pure(_) => {}
            ProofContext::FixedState(context) => {
                if let Some(scope) = context.clause_scope {
                    crate::surface::lowering::elaborate_proof_resource_range_types(
                        &mut resource,
                        scope.function,
                        scope.bindings,
                        context.fixed_state.result.is_some(),
                        Some(context.fixed_state.recorded_states),
                        None,
                        context.spec_definitions,
                    );
                }
            }
            ProofContext::Execution(context) if self.focused_outcome_data().is_some() => {
                if let Some(view) = self.outcome_fixed_state_view() {
                    crate::surface::lowering::elaborate_proof_resource_range_types(
                        &mut resource,
                        context.parsed_function,
                        context.parsed_function.parameter_scope(),
                        view.fixed_state.result.is_some(),
                        Some(view.fixed_state.recorded_states),
                        None,
                        view.spec_definitions,
                    );
                }
            }
            ProofContext::Execution(context) => {
                if let Some(execution) = self.execution() {
                    let next = execution.core.frontier.next_statement_index;
                    crate::surface::lowering::elaborate_proof_resource_range_types(
                        &mut resource,
                        context.parsed_function,
                        context.constants.source_layout.site(next).map_or_else(
                            || context.parsed_function.body_end_scope(),
                            |site| site.scope(),
                        ),
                        super::proof_object::frontier_returned_value(&execution.core.frontier)
                            .is_some(),
                        Some(&execution.presentation.recorded_states),
                        Some(&execution.core.state),
                        context.spec_definitions,
                    );
                }
            }
        }
        resource
    }

    pub(in crate::surface::proof) fn lower_surface_proposition(
        &self,
        surface: &SyntaxProposition,
        description: &str,
    ) -> Result<Proposition, ClickError> {
        self.lower_proposition_in_mode(surface, description, PropositionLoweringMode::Ordinary)
    }

    pub(in crate::surface::proof) fn lower_conjunct_label(
        &self,
        surface: &SyntaxProposition,
    ) -> Result<Proposition, ClickError> {
        self.lower_proposition_in_mode(
            surface,
            "`all` arm label",
            PropositionLoweringMode::ConjunctLabel,
        )
    }

    /// Compose checked proposition values with new clauses. Leave every
    /// subtree without a citation intact for ordinary state-aware lowering.
    /// Use an explicit stack as for logical substitution in the parser.
    fn lower_named_formula(
        &self,
        surface: &SyntaxProposition,
        description: &str,
        mode: PropositionLoweringMode,
    ) -> Result<Option<Proposition>, ClickError> {
        use SyntaxProposition as S;
        if !self.has_named_facts() {
            return Ok(None);
        }
        // A state selector changes where expressions read the program.
        // A bound proposition contains no reads left to evaluate.
        if let S::At {
            selector,
            proposition,
        } = surface
            && let Some(fact) = self.named_fact(proposition)
        {
            let point = S::At {
                selector: selector.clone(),
                proposition: Box::new(crate::surface::bool_truth(crate::surface::bool_literal(
                    true,
                ))),
            };
            self.lower_proposition_in_mode(&point, description, mode)?;
            return Ok(Some(fact.clone()));
        }
        if !matches!(surface, S::Not(_) | S::And(..) | S::Or(..) | S::Implies(..)) {
            return Ok(self.named_fact(surface).cloned());
        }
        let mut pending = vec![(surface, false)];
        let mut values: Vec<Option<Proposition>> = Vec::new();
        while let Some((node, finish)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match node {
                S::Not(body) if !finish => {
                    pending.push((node, true));
                    pending.push((body, false));
                }
                S::Not(_) => {
                    let child = values.pop().expect("negation operand");
                    values.push(child.map(lowered_negation));
                }
                S::And(a, b) | S::Or(a, b) | S::Implies(a, b) => {
                    if !finish {
                        pending.push((node, true));
                        pending.push((b, false));
                        pending.push((a, false));
                        continue;
                    }
                    let right = values.pop().expect("right operand");
                    let left = values.pop().expect("left operand");
                    if left.is_none() && right.is_none() {
                        values.push(None);
                        continue;
                    }
                    let operand = |value: Option<Proposition>, written: &SyntaxProposition| {
                        value
                            .map_or_else(
                                || self.lower_proposition_in_mode(written, description, mode),
                                Ok,
                            )
                            .map(Box::new)
                    };
                    let (left, right) = (operand(left, a)?, operand(right, b)?);
                    values.push(Some(match node {
                        S::And(..) => Proposition::And(left, right),
                        S::Or(..) => Proposition::Or(left, right),
                        _ => Proposition::Implies(left, right),
                    }));
                }
                _ => values.push(self.named_fact(node).cloned()),
            }
        }
        Ok(values.pop().expect("one formula"))
    }

    fn lower_proposition_in_mode(
        &self,
        surface: &SyntaxProposition,
        description: &str,
        mode: PropositionLoweringMode,
    ) -> Result<Proposition, ClickError> {
        if let Some(fact) = self.lower_named_formula(surface, description, mode)? {
            return Ok(fact);
        }
        #[cfg(test)]
        PROPOSITION_LOWERINGS.with(|count| count.set(count.get() + 1));
        match self.context.as_ref() {
            ProofContext::Pure(context) => {
                // A pure goal's universal binders are named only by this
                // goal's retained bindings, and an `obtain`ed machine value
                // only by this proof's locals; the theorem's parameter
                // values mention neither.
                let (surface, local_values) =
                    self.bind_pure_proof_locals_in_proposition(surface)?;
                let surface = &surface;
                let empty_algebraic_values = PersistentBinderMap::default();
                let algebraic_values = algebraic_values_for_surface_proposition(
                    surface,
                    self.structural_induction_setup()
                        .map(|setup| &setup.algebraic_values)
                        .unwrap_or(&empty_algebraic_values),
                    self.local_algebraic_values(),
                );
                let integer_values = integer_values_for_surface_proposition(
                    surface,
                    &context.theorem_context.integer_values,
                    &self.local_integer_values(),
                );
                // The premises in scope at this point of the proof: the
                // theorem's `requires` and every fact already proved, exactly
                // the set the C-proof arms below pass. Without it a stated
                // proposition's evaluation conditions would be discharged
                // against nothing, so `have` could not establish a fact for a
                // later step to use.
                lower_pure_theorem_proposition_for_proof(
                    context.claim_label.printed(),
                    surface,
                    self.facts().assumptions(),
                    context.theorem_context.contract_environment(),
                    &algebraic_values,
                    &integer_values,
                    &local_values,
                    &context.theorem_context.point,
                    context.spec_definitions,
                    mode,
                )
                .map(|(proposition, _)| proposition)
                .map_err(|message| {
                    self.step_error(format!("could not lower {description}: {message}"))
                })
            }
            ProofContext::FixedState(_) | ProofContext::Execution(_) => self
                .read_execution_clause(surface, description, mode)
                .map(|(proposition, _)| proposition),
        }
    }

    /// Lowers a newly stated proof goal against the current symbolic state.
    ///
    /// Fact references may deliberately resolve through a recorded surface
    /// form, but a new goal may not: the same form can name facts
    /// retained from an older state. Selecting such a fact here would let
    /// `have P by close()` check one kernel proposition and serialize a
    /// surface `P` that independently lowers to another.
    pub(super) fn lower_surface_goal(
        &self,
        surface: &SyntaxProposition,
        description: &str,
    ) -> Result<Proposition, ClickError> {
        self.lower_surface_goal_recording_introductions(surface, description)
            .map(|(proposition, _)| proposition)
    }

    /// [`Self::lower_surface_goal`], also returning the head chain the
    /// kernel lowering recorded for the goal it produced, when this context
    /// lowered the goal itself. `None` means no lowering head chain was
    /// recorded for this goal: the proposition came from a recorded
    /// correspondence rather than from a lowering performed here.
    pub(super) fn lower_surface_goal_recording_introductions(
        &self,
        surface: &SyntaxProposition,
        description: &str,
    ) -> Result<(Proposition, Option<crate::kernel::LoweringIntroductions>), ClickError> {
        if let Some(fact) =
            self.lower_named_formula(surface, description, PropositionLoweringMode::Ordinary)?
        {
            return Ok((fact, None));
        }
        #[cfg(test)]
        PROPOSITION_LOWERINGS.with(|count| count.set(count.get() + 1));
        match self.context.as_ref() {
            ProofContext::Pure(context) => {
                let (surface, local_values) =
                    self.bind_pure_proof_locals_in_proposition(surface)?;
                let empty_algebraic_values = PersistentBinderMap::default();
                let mut integer_values = context.theorem_context.integer_values.clone();
                for (name, value) in self.local_integer_values().iter() {
                    integer_values = integer_values.with_inserted(name.clone(), value.clone());
                }
                let surface = self.proposition_obligation().map_or_else(
                    || surface.clone(),
                    |goal| {
                        promote_integer_comparison(
                            &surface,
                            &integer_values,
                            &goal.surface_bindings,
                        )
                    },
                );
                let algebraic_values = algebraic_values_for_surface_proposition(
                    &surface,
                    self.structural_induction_setup()
                        .map(|setup| &setup.algebraic_values)
                        .unwrap_or(&empty_algebraic_values),
                    self.local_algebraic_values(),
                );
                // A newly stated pure goal's evaluation conditions are
                // discharged against the premises in scope where it is
                // stated, like a fixed-state goal below: the theorem's
                // `requires` plus the facts proved so far. This is what makes
                // `have defined(...) by { ... }` before a step reach the step.
                lower_pure_theorem_proposition_recording_introductions(
                    context.claim_label.printed(),
                    &surface,
                    self.facts().assumptions(),
                    context.theorem_context.contract_environment(),
                    &algebraic_values,
                    &integer_values,
                    &local_values,
                    &context.theorem_context.point,
                    context.spec_definitions,
                )
                .map(|(proposition, introductions)| (proposition, Some(introductions)))
                .map_err(|message| {
                    self.step_error(format!("could not lower {description}: {message}"))
                })
            }
            ProofContext::FixedState(_) | ProofContext::Execution(_) => self
                .read_execution_clause(surface, description, PropositionLoweringMode::Ordinary)
                .map(|(proposition, introductions)| (proposition, Some(introductions))),
        }
    }

    /// Read a written equality in its rewrite direction. A native word
    /// equality can erase whether a `to_integer` was signed or unsigned,
    /// so keep the typed operands at the point we evaluate them.
    pub(in crate::surface::proof) fn lower_rewrite_equality(
        &self,
        surface: &SyntaxProposition,
    ) -> Result<Proposition, ClickError> {
        crate::kernel::KernelTerm::with_written_address_order(|| {
            self.lower_proposition_in_mode(
                surface,
                "`rewrite` equality",
                PropositionLoweringMode::Rewrite,
            )
        })
    }

    /// Lowers a Surface proposition a proof step cites as a fact of the
    /// focused goal.
    ///
    /// A citation is lowered like any proposition and then matched by its
    /// kernel term, including one that names an antecedent this goal's own
    /// introductions added. What separates it from a newly stated goal is
    /// that it may name a universal binder this goal introduced, which
    /// resolves through the retained binding rather than through an
    /// independently chosen value.
    pub(in crate::surface::proof) fn lower_cited_surface_proposition(
        &self,
        surface: &SyntaxProposition,
        description: &str,
    ) -> Result<Proposition, ClickError> {
        // The goal's `intro` binders are bound in lowering, as every proof
        // local is, not written into the citation first.
        self.lower_surface_proposition(surface, description)
    }

    /// Materializes only proof-local substitutions named by this explicit
    /// surface input. Work is proportional to the input expression and each
    /// selected name is an indexed persistent-map lookup; unrelated choices
    /// are neither scanned nor cloned.
    pub(super) fn fixed_state_local_substitutions(
        &self,
        names: impl IntoIterator<Item = SurfaceBinder>,
    ) -> BTreeMap<SurfaceBinder, SyntaxTerm> {
        let surface_bindings = self
            .proposition_obligation()
            .map(|goal| &goal.surface_bindings);
        // On a throw outcome the outcome value is the thrown one, which an
        // `exceptional ensures` clause names `exception`.
        let exception = self
            .focused_outcome_data()
            .filter(|data| data.core.is_exceptional)
            .map(|data| {
                SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    data.core.result.clone().into_native(),
                ))
            });
        names
            .into_iter()
            .filter_map(|name| {
                // A checked Integer binder keeps its specification sort.
                // `intro`'s generic surface cursor can also name the variable
                // as a C fragment; that spelling must not override this binding.
                if self.local_integer_values().get(&name).is_some() {
                    return Some((name.clone(), name.reference()));
                }
                surface_bindings
                    .and_then(|bindings| bindings.get(&name))
                    .or_else(|| self.local_binding(&name))
                    .cloned()
                    .or_else(|| match self.context.as_ref() {
                        ProofContext::Pure(context)
                            if self.local_integer_values().get(&name).is_none()
                                && self.known_algebraic_value(&name).is_none() =>
                        {
                            context
                                .theorem_context
                                .declaration_bindings
                                .get(name.written()?)
                                .cloned()
                        }
                        _ => None,
                    })
                    .or_else(|| (name == "exception").then(|| exception.clone()).flatten())
                    .map(|value| (name, value))
            })
            .collect()
    }

    pub(super) fn substitute_fixed_state_locals_in_proposition(
        &self,
        proposition: &SyntaxProposition,
    ) -> Result<SyntaxProposition, ClickError> {
        let mut names = BinderSet::new();
        collect_click_proposition_referenced_binders(proposition, &mut names);
        let substitutions = self.fixed_state_local_substitutions(names);
        if substitutions.is_empty() {
            return Ok(proposition.clone());
        }
        substitute_click_proposition(proposition, &substitutions).map_err(|message| {
            self.step_error(format!("could not substitute proof locals: {message}"))
        })
    }

    /// [`Self::substitute_fixed_state_locals_in_proposition`] for lowering:
    /// a proof local holding a captured machine value is returned to be
    /// bound in the lowering context instead of written into the clause.
    pub(super) fn bind_fixed_state_locals_in_proposition(
        &self,
        proposition: &SyntaxProposition,
    ) -> Result<
        (
            SyntaxProposition,
            PersistentBinderMap<crate::kernel::SpecExpression>,
        ),
        ClickError,
    > {
        let mut names = BinderSet::new();
        collect_click_proposition_referenced_binders(proposition, &mut names);
        let substitutions = self.fixed_state_local_substitutions(names);
        self.bind_proof_local_values(proposition, substitutions)
    }

    /// Splits the captured machine values out of a proof-local substitution
    /// and writes only the rest into `proposition`.
    fn bind_proof_local_values(
        &self,
        proposition: &SyntaxProposition,
        mut substitutions: BTreeMap<SurfaceBinder, SyntaxTerm>,
    ) -> Result<
        (
            SyntaxProposition,
            PersistentBinderMap<crate::kernel::SpecExpression>,
        ),
        ClickError,
    > {
        // Under a quantifier the normal binder-aware lowerer needs a
        // proposition value. Use a spelling of the saved kernel value that
        // round-trips here, never the old expression in the current state.
        if self.has_named_facts()
            && matches!(
                proposition,
                SyntaxProposition::ForAll { .. }
                    | SyntaxProposition::Exists { .. }
                    | SyntaxProposition::RangeAll { .. }
                    | SyntaxProposition::RangeAny { .. }
            )
        {
            let mut names = BinderSet::new();
            collect_click_proposition_referenced_binders(proposition, &mut names);
            for name in names {
                if substitutions.contains_key(&name) {
                    continue;
                }
                let reference = SyntaxProposition::Value(name.reference());
                if let Some(fact) = self.named_fact(&reference) {
                    let written = self.structural_proposition_candidate(fact).ok_or_else(|| {
                        self.step_error(format!(
                            "cannot express the captured fact `{name}` under this quantifier"
                        ))
                    })?;
                    substitutions.insert(name, SyntaxTerm::Proposition(Box::new(written)));
                }
            }
        }
        let mut values = PersistentBinderMap::default();
        substitutions.retain(|name, value| match value {
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                values.insert(
                    name.clone(),
                    crate::kernel::SpecExpression::Value(value.clone()),
                );
                false
            }
            _ => true,
        });
        if substitutions.is_empty() {
            return Ok((proposition.clone(), values));
        }
        let proposition =
            substitute_click_proposition(proposition, &substitutions).map_err(|message| {
                self.step_error(format!("could not substitute proof locals: {message}"))
            })?;
        Ok((proposition, values))
    }

    /// The pure proof locals `proposition` names, resolved for lowering:
    /// a proof local holding a captured machine value is returned to be
    /// bound in the lowering context instead of written into the clause.
    pub(super) fn bind_pure_proof_locals_in_proposition(
        &self,
        proposition: &SyntaxProposition,
    ) -> Result<
        (
            SyntaxProposition,
            PersistentBinderMap<crate::kernel::SpecExpression>,
        ),
        ClickError,
    > {
        let mut names = BinderSet::new();
        collect_click_proposition_referenced_binders(proposition, &mut names);
        let substitutions = self.pure_proof_local_substitutions(names);
        self.bind_proof_local_values(proposition, substitutions)
    }

    fn pure_proof_local_substitutions(
        &self,
        names: BinderSet,
    ) -> BTreeMap<SurfaceBinder, SyntaxTerm> {
        let surface_bindings = self
            .proposition_obligation()
            .map(|goal| &goal.surface_bindings);
        names
            .into_iter()
            .filter_map(|name| {
                surface_bindings
                    .and_then(|bindings| bindings.get(&name))
                    .or_else(|| self.local_binding(&name))
                    .or_else(|| match self.context.as_ref() {
                        ProofContext::Pure(context)
                            if self.local_integer_values().get(&name).is_none()
                                && self.known_algebraic_value(&name).is_none() =>
                        {
                            name.written().and_then(|name| {
                                context.theorem_context.declaration_bindings.get(name)
                            })
                        }
                        _ => None,
                    })
                    .filter(|value| !matches!(value, SyntaxTerm::Binding(bound) if *bound == name))
                    .cloned()
                    .map(|value| (name, value))
            })
            .collect()
    }

    /// A written theorem application with every proof-local name it spells
    /// resolved: goal binders first, then the proof locals a match arm, an
    /// `let { ... } = unfold(...)`, a `let ... = step(...)`, or a loop binder introduced.
    /// Every position that takes a written application resolves it here, so
    /// a name in scope for a `have` goal is in scope as a theorem argument.
    pub(in crate::surface::proof) fn resolve_theorem_application(
        &self,
        application: &TheoremApplication,
    ) -> Result<TheoremApplication, ClickError> {
        Ok(TheoremApplication {
            name: application.name.clone(),
            arguments: application.arguments.with_values(
                application
                    .arguments
                    .iter()
                    .map(|argument| self.substitute_fixed_state_locals_in_expression(argument))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
        })
    }

    pub(super) fn substitute_fixed_state_locals_in_expression(
        &self,
        expression: &SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        let mut names = BinderSet::new();
        collect_contract_expression_referenced_binders(expression, &mut names);
        let substitutions = self.fixed_state_local_substitutions(names);
        if substitutions.is_empty() {
            return Ok(expression.clone());
        }
        substitute_contract_expression(expression, &substitutions).map_err(|message| {
            self.step_error(format!("could not substitute proof locals: {message}"))
        })
    }

    /// Ordinary proof resource operands name the current C locals after lexical
    /// proof bindings have been resolved. Capture only referenced names; the
    /// existing resource lowering still checks reads and ownership.
    pub(super) fn resolve_proof_resource_arguments(
        &self,
        resource: &ResourceClause,
    ) -> Result<ResourceClause, ClickError> {
        let mut resource = self.typed_proof_resource(
            &self.substitute_fixed_state_locals_in_resource_arguments(resource)?,
        );
        let Some(view) = self
            .outcome_fixed_state_view()
            .or_else(|| self.execution_fixed_state_view())
        else {
            return Ok(resource);
        };
        fn call_result(
            argument: &mut SyntaxTerm,
            recorded: &crate::surface::RecordedStates,
        ) -> Result<(), String> {
            if let SyntaxTerm::RegionResult(region) = argument {
                let value = recorded.region_result_value(region)?;
                *argument = SyntaxTerm::ProgramExpression(ProgramExpression::Value(value.into()));
            }
            Ok(())
        }
        fn resolve(
            resource: &mut ResourceClause,
            state: &ExecutionState,
            recorded: &crate::surface::RecordedStates,
        ) -> Result<(), String> {
            if let ResourceClause::Declared {
                arguments,
                parameter_types,
                resource_type_arguments,
                ..
            } = resource
            {
                for nested in resource_type_arguments {
                    resolve(nested, state, recorded)?;
                }
                for (index, argument) in arguments.iter_mut().enumerate() {
                    // A call's result, `statement(0).call(f, 0).result`, is
                    // the value that call returned, as a fact naming it
                    // spells it.
                    if matches!(argument, SyntaxTerm::RegionResult(_)) {
                        call_result(argument, recorded)?;
                        continue;
                    }
                    let substitutions = contract_expression_referenced_names(argument)
                        .into_iter()
                        .filter_map(|name| {
                            // An address-taken enum or abstract local keeps
                            // its value in memory. Capture that same read as
                            // `have` before building a constructor such as
                            // Some(row). A bare aggregate denotes its address
                            // inside a program expression.
                            let value = state
                                .locals()
                                .get(&name)
                                .map(|value| value.clone().into_native())
                                .or_else(|| state.held_local_value(&name))?;
                            Some((
                                name,
                                SyntaxTerm::ProgramExpression(ProgramExpression::value(value)),
                            ))
                        })
                        .collect::<BTreeMap<_, _>>();
                    if !substitutions.is_empty() {
                        *argument = substitute_contract_expression(
                            argument,
                            crate::surface::lowering::ContractSubstitutions::for_current_program_values(
                                &substitutions,
                            ),
                        )?;
                    }
                    // A derived body projects out of its program parameter.
                    // Substitute a typed constructor for that parameter, so
                    // opening and closing use the same expression as a move.
                    if matches!(
                        argument,
                        SyntaxTerm::AlgebraicConstructor { .. }
                            | SyntaxTerm::AlgebraicVariable { .. }
                    ) && let Some(ty) = parameter_types.get(index)
                    {
                        if let SyntaxTerm::AlgebraicConstructor {
                            arguments: fields, ..
                        } = argument
                        {
                            for field in fields {
                                call_result(field, recorded)?;
                            }
                        }
                        let expression = crate::surface::lowering::resource_argument_to_typed_program_expression(argument, *ty)
                            .map_err(|error| error.message().to_string())?;
                        *argument = SyntaxTerm::ProgramExpression(expression);
                    }
                }
            }
            Ok(())
        }
        resolve(
            &mut resource,
            view.fixed_state.state,
            view.fixed_state.recorded_states,
        )
        .map_err(|message| {
            self.step_error(format!(
                "could not resolve current resource arguments: {message}"
            ))
        })?;
        Ok(resource)
    }

    /// The declared resource with proof locals substituted into each of its
    /// arguments; any other clause is returned unchanged.
    pub(super) fn substitute_fixed_state_locals_in_resource_arguments(
        &self,
        resource: &ResourceClause,
    ) -> Result<ResourceClause, ClickError> {
        let ResourceClause::Declared {
            type_schema,
            resource_type_arguments,
            resource_arguments,
            access,
            kind,
            name,
            arguments,
            parameter_types,
        } = resource
        else {
            return Ok(resource.clone());
        };
        Ok(ResourceClause::Declared {
            type_schema: type_schema.clone(),
            resource_type_arguments: resource_type_arguments
                .iter()
                .map(|resource| self.substitute_fixed_state_locals_in_resource_arguments(resource))
                .collect::<Result<_, _>>()?,
            resource_arguments: resource_arguments.clone(),
            access: *access,
            kind: *kind,
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| self.substitute_fixed_state_locals_in_expression(argument))
                .collect::<Result<_, _>>()?,
            parameter_types: parameter_types.clone(),
        })
    }
}

#[cfg(test)]
thread_local! {
    static PROPOSITION_LOWERINGS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static FRONTIER_LOWERINGS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Count actual proposition translations in all proof contexts, including
/// goals with introductions. A resolved name needs no translation.
#[cfg(test)]
pub(super) fn count_lowerings<T>(operation: impl FnOnce() -> T) -> (T, usize) {
    let before = PROPOSITION_LOWERINGS.get();
    let result = operation();
    (result, PROPOSITION_LOWERINGS.get() - before)
}

#[cfg(test)]
mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/surface/proof/surface_lowering/tests.rs");
}
