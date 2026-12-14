//! Lexically scoped constructor cases for execution frontiers and pure goals.
//!
//! The frontier may be a function entry, a point after checked C steps, or a
//! loop body. Where the arms end is the caller's business: a function proof
//! joins them at function exit, while a preservation region runs each to the
//! loop's own boundary and never joins them.

use super::*;
use crate::kernel::proof::CheckedProofCasePartition;
use crate::kernel::{AlgebraicTermNode, AlgebraicValue, Term};

pub(in crate::surface::proof) struct ExecutionMatchPlan {
    partition: Arc<CheckedProofCasePartition>,
    source: Arc<ProofMatch>,
    /// One shared copy of the written `match`, so every arm of this plan
    /// records the same path-aligned case identity.
    arm_case_source: Arc<ProofMatch>,
    case_indices: Vec<usize>,
    matched_instance: Option<crate::kernel::ResourceInstance>,
    bindings: Vec<PersistentBinderMap<SyntaxTerm>>,
    integer_bindings: Vec<PersistentBinderMap<crate::kernel::SpecIntegerExpression>>,
    parent_locals: ProofLocals,
    deferred_base: PersistentSequence<DeferredPostExecutionTactic>,
    excluded: Vec<Option<ProofCertificate>>,
    entry_cases: PersistentSequence<CaseAssumption>,
    trace: Option<std::cell::RefCell<crate::surface::proof_trace::TraceMatch>>,
}

impl ExecutionMatchPlan {
    pub(in crate::surface::proof) fn take_trace(
        &self,
    ) -> Option<crate::surface::proof_trace::TraceMatch> {
        self.trace.as_ref().map(|trace| {
            let mut trace = trace.borrow_mut();
            crate::surface::proof_trace::TraceMatch {
                header: trace.header.clone(),
                source_tactic_path: trace.source_tactic_path.clone(),
                arms: std::mem::take(&mut trace.arms),
            }
        })
    }

    pub(in crate::surface::proof) fn excluded_certificate(
        &self,
        index: usize,
    ) -> Option<&ProofCertificate> {
        self.excluded[index].as_ref()
    }
    pub(in crate::surface::proof) fn arm_holds_false(&self, index: usize) -> bool {
        self.partition
            .facts_for_case(self.case_indices[index])
            .is_some_and(|facts| facts.holds_false())
    }

    /// The arms this match still has to execute: every constructor whose arm
    /// still has an open execution path.
    pub(in crate::surface::proof) fn live_cases(&self) -> Vec<usize> {
        (0..self.excluded.len())
            .filter(|&index| self.excluded[index].is_none())
            .collect()
    }

    /// True when exactly one constructor survives, so its arm runs directly on
    /// the parent frontier and never passes through a terminal join.
    pub(in crate::surface::proof) fn has_sole_live_case(&self) -> bool {
        self.excluded.iter().filter(|case| case.is_none()).count() == 1
    }

    pub(in crate::surface::proof) fn constructor_equality(
        &self,
        index: usize,
    ) -> Result<SyntaxProposition, ClickError> {
        let arm = &self.source.arms[index];
        let Some(Proposition::Equal(_, Term::Algebraic(constructor))) =
            self.partition.case_fact(self.case_indices[index])
        else {
            unreachable!()
        };
        Ok(SyntaxProposition::Comparison {
            left: self.source.scrutinee.clone(),
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::AlgebraicConstructor {
                algebraic_type: AlgebraicTypeApplication {
                    rigid: false,
                    name: constructor.old_form().algebraic_type.name.clone(),
                    arguments: constructor
                        .old_form()
                        .algebraic_type
                        .arguments
                        .iter()
                        .map(super::super::pure_theorems::click_type_from_algebraic_value_type)
                        .collect::<Result<_, _>>()?,
                },
                variant: arm.variant.clone(),
                arguments: arm
                    .bindings
                    .iter()
                    .map(|name| match self.bindings[index].get(name).unwrap() {
                        // A C-typed field's binding holds the kernel value the
                        // case fact assigns it, and that value has no source
                        // spelling. The arm's own binder names it, so a
                        // certificate generated inside the arm prints the
                        // binder the source wrote instead of a kernel variable
                        // id that no later lowering can resolve.
                        SyntaxTerm::ProgramExpression(ProgramExpression::Value(_)) => {
                            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                (name.clone()).into(),
                            ))
                        }
                        expression => expression.clone(),
                    })
                    .collect(),
            },
        })
    }

    /// The surface condition that names one side of a live-arm split: a match
    /// over the same scrutinee that yields `1` exactly on `left`. Excluded
    /// constructors are already impossible, so they take the `0` side.
    pub(in crate::surface::proof) fn condition(&self, left: &[usize]) -> SyntaxProposition {
        match_arm_group_condition(&self.source, left)
    }
}

pub(in crate::surface::proof) fn match_arm_group_condition(
    source: &ProofMatch,
    left: &[usize],
) -> SyntaxProposition {
    let mut selected = vec![false; source.arms.len()];
    for &arm in left {
        selected[arm] = true;
    }
    SyntaxProposition::Comparison {
        left: SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(source.scrutinee.clone()),
            arms: source
                .arms
                .iter()
                .enumerate()
                .map(|(index, arm)| AlgebraicMatchArm {
                    type_name: arm.type_name.clone(),
                    variant: arm.variant.clone(),
                    bindings: arm
                        .bindings
                        .iter()
                        .cloned()
                        .map(SurfaceBinder::from)
                        .collect(),
                    body: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        crate::kernel::int32(u32::from(selected[index])),
                    )),
                })
                .collect(),
        },
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::ProgramExpression(ProgramExpression::value(crate::kernel::int32(1))),
    }
}

/// Tags one deferred post-execution tactic, and everything a surface `if` or
/// `branch` nests inside it, with the match arm's binding scope.
///
/// Ordered finalization flattens those arms and applies each selected tactic
/// to the outcome proof, so a tactic written inside a nested arm reaches that
/// proof on its own. Tagging only the outermost entry left every nested
/// tactic without the arm's field bindings.
fn attach_arm_lexical_scope(
    tactic: &mut DeferredPostExecutionTactic,
    scope: &PersistentBinderMap<SyntaxTerm>,
) {
    if tactic.lexical_bindings.is_none() {
        tactic.lexical_bindings = Some(scope.clone());
    }
    if let PostExecutionTactic::If {
        then_tactics,
        else_tactics,
        ..
    } = &mut tactic.tactic
    {
        for nested in Arc::make_mut(then_tactics)
            .iter_mut()
            .chain(Arc::make_mut(else_tactics).iter_mut())
        {
            attach_arm_lexical_scope(nested, scope);
        }
    }
}

/// The inputs available when a return match is reached. Before the
/// outcome is opened, the path's facts lower the expression and the
/// partition's authority supplies its checked premises.
pub(in crate::surface::proof) enum OutcomeMatchInput<'a> {
    Candidate {
        state: &'a ExecutionState,
        query: &'a PureFactStore,
        authority: &'a PureFactStore,
        recorded_states: &'a RecordedStates,
    },
    Focused {
        outcome: &'a OutcomeProofData,
        facts: &'a PureFactStore,
    },
}

/// A constructor partition and the written arm for each of its cases.
pub(in crate::surface::proof) struct OutcomeMatchCases {
    pub(in crate::surface::proof) partition: Arc<CheckedProofCasePartition>,
    arms: Vec<OutcomeMatchArm>,
}

struct OutcomeMatchArm {
    case: usize,
    written: usize,
    bindings: PersistentBinderMap<SyntaxTerm>,
    integer_bindings: PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
}

impl OutcomeMatchCases {
    pub(in crate::surface::proof) fn arm(
        &self,
        case: usize,
    ) -> Result<OutcomeMatchSelection, ClickError> {
        let arm = self
            .arms
            .get(case)
            .ok_or_else(|| ClickError::new("a `match` constructor case has no written arm"))?;
        Ok(OutcomeMatchSelection {
            written: arm.written,
            values: arm.bindings.clone(),
            integers: arm.integer_bindings.clone(),
        })
    }
}

impl<'a> Proof<'a> {
    /// Establishes the one marker shared by ordinary and scoped match checking.
    pub(in crate::surface::proof) fn prepare_execution_match(
        &self,
        ensuring: bool,
        source_index: usize,
    ) -> Result<Self, ClickError> {
        let proof = if ensuring {
            self.prepare_entry_interface()?
        } else {
            self.clone()
        };
        let proof = if crate::surface::proof_trace::enabled_for(proof.claim_label()) {
            proof.at_source_tactic(source_index)
        } else {
            proof
        };
        Ok(proof.begin_execution_match())
    }

    pub(in crate::surface::proof) fn begin_execution_match(&self) -> Self {
        Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state: self.state.clone(),
            node: Arc::new(ProofNode {
                path_memo: Default::default(),
                parent: Some(self.node.clone()),
                step: None,
                focused_branch: self.focused_branch_id(),
                depth: self.node.depth,
                // This marker belongs only to the current lineage. A later
                // sibling must not follow it into this arm's nested matches.
                split_branches: vec![self.focused_branch_id()],
            }),
        }
    }

    pub(in crate::surface::proof) fn execution_match_arm_certificate(
        &self,
        marker: &ProofCheckpoint<'a>,
    ) -> Result<ProofCertificate, ClickError> {
        self.certificate_after_node(Some(&marker.node))
    }
    /// This proof with the loop's pass count in scope: `iterations` names
    /// `count`, the head's count for a pass's proof.
    pub(in crate::surface::proof) fn with_loop_iterations(
        &self,
        count: &crate::kernel::IntegerTerm,
    ) -> Self {
        let mut locals = self.state.locals().clone();
        locals.set_integer_values(locals.integer_values.with_inserted(
            crate::surface::LOOP_ITERATIONS_NAME.to_string(),
            crate::kernel::SpecIntegerExpression::Term(count.clone().into()),
        ));
        self.with_kernel_state(self.state.with_locals(locals))
    }

    pub(in crate::surface::proof) fn with_surface_local_scope(
        &self,
        bindings: &PersistentBinderMap<SyntaxTerm>,
    ) -> Self {
        let mut locals = self.state.locals().clone();
        locals.set_values(bindings.clone());
        self.with_kernel_state(self.state.with_locals(locals))
    }

    pub(in crate::surface::proof) fn surface_local_scope(&self) -> PersistentBinderMap<SyntaxTerm> {
        self.state.locals().values.clone()
    }

    pub(in crate::surface::proof) fn integer_local_scope(
        &self,
    ) -> PersistentBinderMap<crate::kernel::SpecIntegerExpression> {
        self.state.locals().integer_values.clone()
    }

    pub(in crate::surface::proof) fn with_integer_local_scope(
        &self,
        bindings: PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    ) -> Self {
        let mut locals = self.state.locals().clone();
        locals.set_integer_values(bindings);
        self.with_kernel_state(self.state.with_locals(locals))
    }

    /// Apply only the changed source bindings to an outcome with checked
    /// locals. Remove expired obtains from every typed binding map.
    pub(in crate::surface::proof) fn update_deferred_outcome_locals(
        &self,
        previous: Option<&PersistentBinderMap<SyntaxTerm>>,
        scope: Option<&PersistentBinderMap<SyntaxTerm>>,
        obtained: &PersistentBinderMap<SyntaxTerm>,
        expired: &[String],
    ) -> Self {
        let mut locals = self.state.locals().clone();
        let mut values = locals.values.clone();
        if let (Some(previous), Some(scope)) = (previous, scope) {
            for (name, _, replacement) in previous.diff(scope) {
                match replacement.or_else(|| obtained.get(name)) {
                    Some(value) => values.insert(name.clone(), value.clone()),
                    None => values.remove(name),
                }
            }
        }
        let source = scope.or(previous);
        let mut integers = locals.integer_values.clone();
        let mut algebraics = locals.algebraic_values.clone();
        for name in expired {
            if let Some(value) = source.and_then(|source| source.get(name)) {
                values.insert(name.clone(), value.clone());
            } else {
                values.remove(name);
            }
            integers.remove(name);
            algebraics.remove(name);
        }
        locals.set_values(values);
        locals.set_integer_values(integers);
        locals.set_algebraic_values(algebraics);
        self.with_kernel_state(self.state.with_locals(locals))
    }

    pub(in crate::surface::proof) fn scope_call_payload(
        &self,
        scope: Option<&PersistentBinderMap<SyntaxTerm>>,
        name: &str,
        value: StoredExecutionValue,
    ) -> PersistentBinderMap<SyntaxTerm> {
        scope.unwrap_or(&self.state.locals().values).with_inserted(
            name.to_owned(),
            SyntaxTerm::ProgramExpression(ProgramExpression::value(value)),
        )
    }

    /// The constructor each written arm of `source` stands for, by index in
    /// the scrutinee's datatype. Every constructor has exactly one arm, with
    /// one fresh binder per field.
    fn match_case_indices(
        &self,
        source: &ProofMatch,
        value: &crate::kernel::AlgebraicTerm,
        frontier_locals: &crate::kernel::LocalEnvironment,
    ) -> Result<Vec<usize>, ClickError> {
        let variants = &value.algebraic_type.variants;
        if source.arms.len() != variants.len() {
            return Err(self
                .step_error("proof `match` must cover every constructor exactly once")
                .with_failed_tactic("match")
                .with_proof_refusal(crate::surface::ProofRefusal::Tactic));
        }
        let indices: BTreeMap<_, _> = variants
            .iter()
            .enumerate()
            .map(|(index, variant)| (variant.name.as_str(), index))
            .collect();
        let mut seen = BTreeSet::new();
        let mut case_indices = Vec::with_capacity(source.arms.len());
        for arm in &source.arms {
            let Some(&index) = indices.get(arm.variant.as_str()) else {
                return Err(self.step_error(format!(
                    "unknown match constructor `{}::{}`",
                    arm.type_name, arm.variant
                )));
            };
            if arm.type_name != value.algebraic_type.name || !seen.insert(index) {
                return Err(
                    self.step_error("proof `match` has a duplicate constructor or wrong datatype")
                );
            }
            if arm.bindings.len() != variants[index].fields.len() {
                return Err(self.step_error(format!(
                    "match constructor `{}` has the wrong number of field bindings",
                    arm.variant
                )));
            }
            let mut names = BTreeSet::new();
            for name in &arm.bindings {
                if name == "result"
                    || !names.insert(name)
                    || self.state.locals().values.contains_key(name)
                    || frontier_locals.contains_name(name)
                {
                    return Err(
                        self.step_error(format!("match binding `{name}` is already in scope"))
                    );
                }
            }
            case_indices.push(index);
        }
        Ok(case_indices)
    }

    /// Each written arm's field bindings in its case of `partition`, over
    /// this proof's local scope.
    #[allow(clippy::type_complexity)]
    fn match_arm_bindings(
        &self,
        source: &ProofMatch,
        partition: &CheckedProofCasePartition,
        case_indices: &[usize],
        value: &crate::kernel::AlgebraicTerm,
    ) -> Result<
        (
            Vec<PersistentBinderMap<SyntaxTerm>>,
            Vec<PersistentBinderMap<crate::kernel::SpecIntegerExpression>>,
        ),
        ClickError,
    > {
        let mut bindings = Vec::with_capacity(source.arms.len());
        let mut integer_bindings = Vec::with_capacity(source.arms.len());
        for (arm, &index) in source.arms.iter().zip(case_indices) {
            let Some(Proposition::Equal(_, Term::Algebraic(constructor))) =
                partition.case_fact(index)
            else {
                unreachable!()
            };
            let AlgebraicTermNode::Constructor { fields, .. } = &constructor.old_form().node else {
                unreachable!()
            };
            let mut scope = self.state.locals().values.clone();
            let mut integer_scope = self.state.locals().integer_values.clone();
            for (field_index, (name, field)) in arm.bindings.iter().zip(fields).enumerate() {
                let expression = match field {
                    AlgebraicValue::Program(value) => {
                        SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone()))
                    }
                    AlgebraicValue::Algebraic(binding) => {
                        // A concrete scrutinee already carries immutable payload
                        // identities. Constructor injectivity in the checked arm
                        // relates the fresh pattern variable to that payload.
                        // Keep an existing surface variable's spelling, just as
                        // C payloads above keep their checked program spelling.
                        let value = crate::kernel::arm_algebraic_payload_spelling(
                            value,
                            &arm.variant,
                            field_index,
                        )
                        .unwrap_or(binding);
                        let AlgebraicTermNode::Variable(variable) = value.node else {
                            unreachable!()
                        };
                        SyntaxTerm::AlgebraicVariable {
                            name: name.clone().into(), binder_index: variable.algebraic_binder_index().expect("a case binder is an algebraic binder") as usize,
                            algebraic_type: AlgebraicTypeApplication {
                                rigid: value.algebraic_type.rigid, name: value.algebraic_type.name.clone(),
                                arguments: value.algebraic_type.arguments.iter().map(super::super::pure_theorems::click_type_from_algebraic_value_type).collect::<Result<_,_>>()?,
                            },
                        }
                    }
                    AlgebraicValue::Integer(value) => {
                        integer_scope = integer_scope.with_inserted(
                            name.clone(),
                            crate::kernel::SpecIntegerExpression::Term(value.clone().into()),
                        );
                        SyntaxTerm::Binding(name.clone())
                    }
                };
                scope = scope.with_inserted(name.clone(), expression);
            }
            bindings.push(scope);
            integer_bindings.push(integer_scope);
        }
        Ok((bindings, integer_bindings))
    }

    /// The value of a deferred `match`'s scrutinee on one outcome path:
    /// its datatype term over that path's return `state`, under `query`.
    fn outcome_match_scrutinee(
        &self,
        source: &ProofMatch,
        state: &ExecutionState,
        query: &PureFactStore,
        retained_states: &RecordedStates,
    ) -> Result<crate::kernel::AlgebraicTerm, ClickError> {
        let (parameters, pre_state, definitions) = match self.context.as_ref() {
            ProofContext::Execution(context) => {
                let execution = self.execution().ok_or_else(|| {
                    self.step_error("a `match` after execution lost its execution")
                })?;
                (
                    context.parameter_binding(),
                    context.old_reference_state(&execution.core.frontier, state),
                    context.spec_definitions,
                )
            }
            ProofContext::FixedState(context) => (
                context.parameter_binding,
                context.fixed_state.pre_state,
                context.spec_definitions,
            ),
            _ => {
                return Err(
                    self.step_error("a `match` after execution requires a C execution proof")
                );
            }
        };
        let equation = SyntaxProposition::Comparison {
            left: source.scrutinee.clone(),
            operator: ComparisonOperator::Equal,
            right: source.scrutinee.clone(),
        };
        let SyntaxProposition::Comparison {
            left: expression, ..
        } = self.substitute_fixed_state_locals_in_proposition(&equation)?
        else {
            unreachable!()
        };
        let values =
            parameter_values(parameters).map_err(|error| self.step_error(error.message))?;
        let array_refs =
            array_refs_for_parameters(parameters.parameters, &values, &state.program_point());
        capture_fixed_state_algebraic_value(
            &expression,
            query.assumptions(),
            ContractEnvironment::new(&values, &array_refs).with_parameters(parameters),
            Default::default(),
            &self.state.locals().integer_values,
            FixedStateFrame::new(pre_state, state, None, retained_states),
            definitions,
        )
        .map_err(|message| {
            self.step_error(format!(
                "could not lower the scrutinee of a `match` after execution: {message}"
            ))
        })
    }

    /// Prepare the same constructor cases and binders for both an original
    /// return path and a match reached while its return proof is running.
    pub(in crate::surface::proof) fn outcome_match_cases(
        &self,
        source: &ProofMatch,
        input: OutcomeMatchInput<'_>,
    ) -> Result<OutcomeMatchCases, ClickError> {
        let execution = self
            .execution()
            .ok_or_else(|| self.step_error("a `match` after execution lost its execution"))?;
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("a `match` after execution requires a C execution proof"));
        };
        let (state, query, authority, recorded_states, partition_state, field, definitions) =
            match input {
                OutcomeMatchInput::Candidate {
                    state,
                    query,
                    authority,
                    recorded_states,
                } => (
                    state,
                    query,
                    authority,
                    recorded_states,
                    &execution.core.state,
                    None,
                    context.function.composite_resource_definitions(),
                ),
                OutcomeMatchInput::Focused { outcome, facts } => {
                    let state = &outcome.core.state;
                    let field = Self::match_resource_projection(&source.scrutinee, state);
                    let definitions = if field.is_some() {
                        context.function.composite_resource_definitions()
                    } else {
                        &[]
                    };
                    (
                        &**state,
                        facts,
                        facts,
                        &outcome.recorded_states,
                        state,
                        field,
                        definitions,
                    )
                }
            };
        let value = self.outcome_match_scrutinee(source, state, query, recorded_states)?;
        let case_indices = self.match_case_indices(source, &value, partition_state.locals())?;
        let (partition, _) = execution
            .core
            .algebraic_case_partition_at(
                partition_state,
                authority,
                &value,
                definitions,
                field.as_ref(),
                &context.constants.case_binders,
            )
            .ok_or_else(|| {
                self.step_error("a `match` after execution requires a supported ADT scrutinee")
            })?;
        let (bindings, integer_bindings) =
            self.match_arm_bindings(source, &partition, &case_indices, &value)?;
        let mut arms: Vec<_> = case_indices
            .into_iter()
            .zip(bindings)
            .zip(integer_bindings)
            .enumerate()
            .map(|(written, ((case, bindings), integers))| OutcomeMatchArm {
                case,
                written,
                bindings,
                integer_bindings: integers,
            })
            .collect();
        arms.sort_unstable_by_key(|arm| arm.case);
        Ok(OutcomeMatchCases { partition, arms })
    }

    fn match_resource_projection(
        expression: &SyntaxTerm,
        state: &ExecutionState,
    ) -> Option<crate::kernel::ResourceFieldProjection> {
        match expression {
            SyntaxTerm::ResourceField(access) => {
                let name = access.projected_name();
                if let Some((instance, field_index)) = state.projected_resource_field(
                    access.identity,
                    &access.children,
                    access.field_index,
                    name.as_deref(),
                ) {
                    Some(crate::kernel::ResourceFieldProjection {
                        identity: instance.identity().into(),
                        children: Vec::new(),
                        field_name: None,
                        field_index,
                        at_entry: false,
                    })
                } else {
                    Some(crate::kernel::ResourceFieldProjection {
                        identity: access.identity,
                        children: access.children.clone(),
                        field_name: name,
                        field_index: access.field_index,
                        at_entry: false,
                    })
                }
            }
            _ => None,
        }
    }

    pub(in crate::surface::proof) fn check_return_restoration(
        &self,
        entry: &Self,
        split: &str,
    ) -> Result<(), ClickError> {
        let before = entry
            .focused_outcome_data()
            .ok_or_else(|| entry.step_error("return join requires an outcome"))?;
        let after = self
            .focused_outcome_data()
            .ok_or_else(|| self.step_error("return arm left its outcome"))?;
        if !after
            .core
            .state
            .restores_outcome_resource_state(&before.core.state)
        {
            return Err(self.step_error(format!(
                "return {split} arm must restore its resource state before rejoining"
            )));
        }
        Ok(())
    }

    /// Split only the disjunctions introduced by the written arm list.
    /// An individual arm may itself assume a disjunction.
    pub(in crate::surface::proof) fn case_conditions(
        &self,
        disjunction: &SyntaxProposition,
        width: usize,
    ) -> Result<Vec<SyntaxProposition>, ClickError> {
        let mut conditions = Vec::with_capacity(width);
        let mut remaining = disjunction;
        while conditions.len() + 1 < width {
            let SyntaxProposition::Or(left, right) = remaining else {
                return Err(self.step_error("missing case assumption"));
            };
            conditions.push((**right).clone());
            remaining = left;
        }
        conditions.push(remaining.clone());
        conditions.reverse();
        Ok(conditions)
    }

    /// Check coverage before granting any arm its hypothesis.
    pub(in crate::surface::proof) fn return_split_arms(
        &self,
        condition: &SyntaxProposition,
        disjunction: bool,
        width: usize,
    ) -> Result<Option<Vec<Self>>, ClickError> {
        let lowered = self.lower_surface_proposition(condition, "return split")?;
        let partition = if width > 2 {
            crate::kernel::proof::CheckedProofCasePartition::from_disjunction(
                self.facts(),
                lowered,
                width,
            )
        } else {
            let [left, right] = if disjunction {
                let Proposition::Or(left, right) = lowered else {
                    return Err(self.step_error("expected a disjunction for cases"));
                };
                [*left, *right]
            } else {
                [
                    crate::kernel::canonical_condition_fact(&lowered),
                    crate::kernel::canonical_condition_fact(&Proposition::Not(Box::new(lowered))),
                ]
            };
            crate::kernel::proof::CheckedProofCasePartition::check(self.facts(), left, right)
        };
        let Some(partition) = partition else {
            return Ok(None);
        };
        let enter = |index| {
            let facts = partition
                .facts_for_case(index)
                .ok_or_else(|| self.step_error("missing return case"))?;
            self.enter_return_case(self.state.locals().clone(), facts)
        };
        (0..width)
            .map(enter)
            .collect::<Result<Vec<_>, _>>()
            .map(Some)
    }

    /// Check a return match whose arms make temporary resource changes.
    /// Every live constructor is checked against its own facts. Each arm
    /// restores the input state before the shared continuation can run.
    pub(in crate::surface::proof) fn try_join_balanced_return_match(
        &self,
        source: &ProofMatch,
        mut check_arm: impl FnMut(Self, usize) -> Result<Self, ClickError>,
    ) -> Result<Option<ProofCertificate>, ClickError> {
        let data = self.focused_outcome_data().ok_or_else(|| {
            self.step_error("post-execution `match` requires a focused outcome goal")
        })?;
        let cases = self.outcome_match_cases(
            source,
            OutcomeMatchInput::Focused {
                outcome: data,
                facts: self.facts(),
            },
        )?;
        let live = cases.partition.live_cases().collect::<Vec<_>>();
        if live.len() < 2
            || cases
                .partition
                .sole_case_at(self.facts(), &data.core.state)
                .is_some()
        {
            return Ok(None);
        }
        let marker = self.checkpoint();
        let mut proofs =
            vec![ProofCertificate::from_validated_steps(Vec::new()); source.arms.len()];
        for case in live {
            let arm = &cases.arms[case];
            let facts = cases
                .partition
                .facts_for_case(case)
                .expect("live constructor case");
            let entered = self
                .enter_outcome_match_case(arm, facts)?
                .with_surface_local_scope(&arm.bindings);
            let checked = check_arm(entered, arm.written)?;
            proofs[arm.written] = checked.certificate_since(&marker)?;
        }
        Ok(Some(ProofCertificate::from_validated_steps(vec![
            source.certificate_step(source.ensuring.clone(), proofs),
        ])))
    }

    /// Install the facts shared by every checked arm after the resource
    /// state has been restored, keeping only their enclosing spellings.
    pub(in crate::surface::proof) fn publish_restored_return_facts(
        &self,
        common: impl IntoIterator<Item = (Proposition, SyntaxProposition)>,
    ) -> Result<Self, ClickError> {
        let Some(Obligation::FunctionOutcome(goal)) = self.focused_obligation() else {
            return Err(self.step_error("return match join lost its outcome goal"));
        };
        let mut goal = goal.clone();
        let mut facts = self.facts().clone();
        let mut added = Vec::new();
        for (fact, surface) in common {
            if fact.is_kernel_authority()
                || facts.contains_top_level(&fact)
                || !self
                    .lower_proposition_spelling(&surface)
                    .is_ok_and(|lowered| {
                        crate::kernel::proof::propositions_are_alpha_equal(&lowered, &fact)
                    })
            {
                continue;
            }
            Arc::make_mut(&mut goal.data)
                .surface_propositions
                .record_lowering(&surface, &fact)?;
            facts = facts.with_kernel_checked_have(fact.clone());
            added.push(fact);
        }
        if added.is_empty() {
            return Ok(self.clone());
        }
        let state = self
            .state
            .publish_checked_focused_transition(
                Obligation::FunctionOutcome(goal),
                facts,
                self.execution().cloned().map(Arc::new),
                added.clone(),
                added,
            )
            .map_err(|_| self.step_error("return match join lost its open goal"))?;
        Ok(self.with_kernel_state(state))
    }

    /// Enter a constructor which is already forced by the checked outcome.
    /// All other cases are contradictory under this outcome's own facts.
    pub(in crate::surface::proof) fn enter_decided_outcome_match(
        &self,
        source: &ProofMatch,
    ) -> Result<(Self, usize, PersistentBinderMap<SyntaxTerm>), ClickError> {
        let data = self.focused_outcome_data().ok_or_else(|| {
            self.step_error("post-execution `match` requires a focused outcome goal")
        })?;
        let cases = self.outcome_match_cases(
            source,
            OutcomeMatchInput::Focused {
                outcome: data,
                facts: self.facts(),
            },
        )?;
        let (case, facts) = cases.partition.sole_case_at(self.facts(), &data.core.state).ok_or_else(|| {
            self.step_error("this `match` needs to split the current return path, which Click cannot do here; use a fact-only `ensuring` join")
                .with_failed_tactic("match")
        })?;
        let arm = &cases.arms[case];
        let successor = self.enter_outcome_match_case(arm, facts)?;
        Ok((successor, arm.written, arm.bindings.clone()))
    }

    fn enter_outcome_match_case(
        &self,
        arm: &OutcomeMatchArm,
        facts: PureFactStore,
    ) -> Result<Self, ClickError> {
        let mut locals = self.state.locals().clone();
        locals.set_integer_values(arm.integer_bindings.clone());
        self.enter_return_case(locals, facts)
    }

    fn enter_return_case(
        &self,
        locals: ProofLocals,
        facts: PureFactStore,
    ) -> Result<Self, ClickError> {
        let additions = facts
            .introduced_since(self.facts())
            .ok_or_else(|| self.step_error("the case has a different outcome fact root"))?;
        let transition =
            self.checked_fact_transition(locals, facts, false, additions.clone(), additions);
        Ok(self.with_kernel_state(self.publish_checked_transition(transition)?))
    }

    pub(in crate::surface::proof) fn plan_execution_match(
        &self,
        source: &Arc<ProofMatch>,
    ) -> Result<ExecutionMatchPlan, ClickError> {
        let equation = SyntaxProposition::Comparison {
            left: source.scrutinee.clone(),
            operator: ComparisonOperator::Equal,
            right: source.scrutinee.clone(),
        };
        let execution = self
            .execution()
            .ok_or_else(|| self.step_error("proof `match` requires an execution frontier"))?;
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("proof `match` currently requires a C execution proof"));
        };
        let SyntaxProposition::Comparison {
            left: expression, ..
        } = self.substitute_fixed_state_locals_in_proposition(&equation)?
        else {
            unreachable!()
        };
        // A direct resource-field match has one indexed semantic owner. Pass
        // that exact projection into the kernel partition so constructor-arm
        // facts are checked for this instance without searching unrelated
        // resources. Other algebraic expressions remain ordinary matches.
        let matched_resource_field =
            Self::match_resource_projection(&expression, &execution.core.state);
        let matched_instance = matched_resource_field.as_ref().and_then(|projection| {
            execution
                .core
                .state
                .resource_instance_at_path(projection.identity, &projection.children)
                .cloned()
        });
        let values = parameter_values(context.parameter_binding())
            .map_err(|error| self.step_error(error.message))?;
        let array_refs = array_refs_for_parameters(
            context.parsed_function.parameters(),
            &values,
            &execution.core.state.program_point(),
        );
        // A Rust `match` of a local that is no parameter, such as a call's
        // result, splits the algebraic value the local holds here, the one
        // its variant tests read.
        let local = match &expression {
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if !values.contains_key(name) && !self.state.locals().values.contains_key(name) => {
                execution.core.state.locals().get(name).and_then(|value| {
                    if !matches!(value.program_type(), ProgramType::Parameter(_)) {
                        return None;
                    }
                    match value.native().as_ref() {
                        ProgramValue::Parameter(term) => Some((**term).clone()),
                        _ => None,
                    }
                })
            }
            _ => None,
        };
        let value = match local {
            Some(term) => term,
            None => capture_fixed_state_algebraic_value(
                &expression,
                self.facts().assumptions(),
                ContractEnvironment::new(&values, &array_refs)
                    .with_parameters(context.parameter_binding()),
                Default::default(),
                &PersistentBinderMap::default(),
                FixedStateFrame::new(
                    context.old_reference_state(&execution.core.frontier, &execution.core.state),
                    &execution.core.state,
                    None,
                    &execution.presentation.recorded_states,
                ),
                context.spec_definitions,
            )
            .map_err(|message| {
                self.step_error(format!("could not lower match scrutinee: {message}"))
            })?,
        };
        let case_indices =
            self.match_case_indices(source, &value, execution.core.state.locals())?;
        // Each case binder is an algebraic binder the session's allocator
        // issues: fresh by construction, whatever scope this match is in.
        let (partition, _) = execution
            .core
            .algebraic_case_partition(
                self.facts(),
                &value,
                context.function.composite_resource_definitions(),
                matched_resource_field.as_ref(),
                &context.constants.case_binders,
            )
            .ok_or_else(|| {
                self.step_error(
                    "proof `match` requires a supported ADT scrutinee at this execution frontier",
                )
            })?;
        let (bindings, integer_bindings) =
            self.match_arm_bindings(source, &partition, &case_indices, &value)?;
        let parent_locals = self.state.locals().clone();
        let plan = ExecutionMatchPlan {
            partition,
            source: Arc::clone(source),
            arm_case_source: Arc::clone(source),
            case_indices,
            matched_instance,
            bindings,
            integer_bindings,
            parent_locals,
            deferred_base: execution.presentation.post_execution_tactics.clone(),
            excluded: vec![None; source.arms.len()],
            entry_cases: execution.presentation.case_assumptions.clone(),
            trace: crate::surface::proof_trace::enabled_for(self.claim_label()).then(|| {
                std::cell::RefCell::new(crate::surface::proof_trace::TraceMatch {
                    header: format!(
                        "{}: match",
                        self.site().path().unwrap_or_else(|| "checked match".into())
                    ),
                    source_tactic_path: self.site().source_tactic_path(),
                    arms: (0..source.arms.len()).map(|_| None).collect(),
                })
            }),
        };
        Ok(plan)
    }

    /// Uses the arm's indexed falsehood to exclude this constructor.
    pub(in crate::surface::proof) fn execution_match_arm_unreachable(
        &self,
        plan: &ExecutionMatchPlan,
        index: usize,
    ) -> Option<Arc<CheckedProofCasePartition>> {
        plan.partition
            .excluding_constructor_case_in(plan.case_indices[index], self.facts())
    }

    /// Publishes the retained partition and the closed arm's certificate.
    /// `self` is the successor of the bridge and its terminal closure.
    /// `entered` is the checkpoint taken on entry to that arm.
    pub(in crate::surface::proof) fn finish_execution_match_arm_exclusion(
        &self,
        plan: &mut ExecutionMatchPlan,
        index: usize,
        entered: &ProofCheckpoint<'a>,
        partition: Arc<CheckedProofCasePartition>,
    ) -> Result<(), ClickError> {
        plan.excluded[index] = Some(self.execution_match_arm_certificate(entered)?);
        self.record_execution_match_arm_trace(plan, index, entered);
        plan.partition = partition;
        Ok(())
    }

    pub(in crate::surface::proof) fn enter_execution_match_arm(
        &self,
        plan: &ExecutionMatchPlan,
        index: usize,
    ) -> Result<Self, ClickError> {
        let state = self
            .state
            .introduce_frontier_match_case(plan.partition.clone(), plan.case_indices[index])
            .map_err(|message| self.step_error(message))?;
        let mut locals = plan.parent_locals.clone();
        locals.set_values(plan.bindings[index].clone());
        locals.set_integer_values(plan.integer_bindings[index].clone());
        let arm = &plan.source.arms[index];
        let surface = plan.constructor_equality(index)?;
        let case = plan
            .partition
            .case_fact(plan.case_indices[index])
            .unwrap()
            .clone();
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!();
        };
        let tactic_index = context.tactic_index;
        // The split's constructor equation remains a fact of its arm.
        // Expansion can spell a whole-function match directly only at entry.
        let at_function_entry = self
            .execution()
            .is_some_and(|execution| execution.core.frontier.is_at_function_entry());
        // Where the arms complete the function proof, the `match` step is
        // assembled from the arm certificates by `finish_execution_match`.
        // Where they do not — a loop body, whose arms each close the
        // invariants on their own path — each arm is a separate certified
        // path, so record the arm as a path-aligned case and note where in
        // this path's tactics it was taken. Path merging rebuilds the `match`
        // from those.
        let arm_case = ProofMatchArmCase {
            source: plan.arm_case_source.clone(),
            destination: ProofMatchDestination::Constructor(index),
        };
        // This path's own steps: the proof also retains the steps of the
        // arms checked before this one, which are not on this arm's path.
        let tactic_offset = self.path_step_count()?;
        let proof = self.with_kernel_state(state.with_locals(locals));
        let function_values = parameter_values(context.parameter_binding())?;
        let clause_presentations = if let Some(instance) = plan.matched_instance.as_ref() {
            crate::surface::proof::resources::pair_instance_body_clause_presentations(
                context.resource_environment,
                context.spec_definitions.functions,
                instance,
                self.scope_name_of(instance.identity()).as_deref(),
                plan.partition
                    .body_clauses_for_case(plan.case_indices[index])
                    .unwrap_or_default(),
                &function_values,
                Some(&arm.bindings),
            )?
        } else {
            Vec::new()
        };
        // The kernel producer pairs these checked clauses with the facts it
        // introduced. Consume that result directly; comparing the freshly
        // produced facts again would reject equivalent retained carriers.
        // Spell what the arm adds besides its case, a premise's instance
        // `s_circle_0 < 4294967295u32` above all, with the arm's binders, so
        // a certificate in the arm or after it can cite it.
        let binder_names = arm
            .bindings
            .iter()
            .filter_map(|name| match plan.bindings[index].get(name)? {
                SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                    let numeric = value.retained().numeric_value();
                    match numeric.value().written_machine() {
                        Some((format, word)) if format.format().bits() <= 64 => {
                            word.written_input_view().variable().copied()
                        }
                        None if numeric.program_type() == ProgramType::Bool => {
                            crate::kernel::single_variable_of_program_value(numeric.old_form())
                        }
                        _ => None,
                    }
                }
                .map(|variable| (variable, SurfaceBinder::from(name))),
                _ => None,
            })
            .collect::<BTreeMap<_, _>>();
        let execution = proof
            .execution()
            .ok_or_else(|| self.step_error("match arm lost its execution frontier"))?;
        // The case itself is spelled again when its value is a parameter's
        // that the scrutinee, a local, copies: `o == Option::Some(..)`
        // beside `local == Option::Some(..)`, so goals about `o` reduce.
        let instance_spellings = plan
            .partition
            .additions_for_case(plan.case_indices[index])
            .iter()
            .filter_map(|fact| {
                crate::surface::proof::surface_synthesis::synthesize_surface_proposition_with_names(
                    fact,
                    context.parameter_binding(),
                    &execution.core.state,
                    &binder_names,
                )
                .filter(|spelled| *fact != case || *spelled != surface)
                .map(|spelled| (spelled, fact.clone()))
            })
            .collect::<Vec<_>>();
        let (proof, result) = proof.edit_execution_presentation(|presentation| {
            presentation
                .surface_propositions
                .record_lowering(&surface, &case)?;
            for (spelled, fact) in &instance_spellings {
                presentation
                    .surface_propositions
                    .record_lowering(spelled, fact)?;
            }
            for clause in &clause_presentations {
                presentation.resource_body_clauses.push(clause.clone());
            }
            presentation.case_assumptions.push(CaseAssumption {
                loop_guard: None,
                disjunction_arm: None,
                tactic_index,
                condition: surface.clone(),
                value: true,
                fact: Some(case),
                match_arm: Some(arm_case),
            });
            if !at_function_entry && presentation.surface_record.blocker.is_none() {
                presentation
                    .surface_record
                    .path_choices
                    .push(SurfacePathChoice {
                        occurrence: tactic_index,
                        selector: SurfacePathSelector::Proposition(surface),
                        value: true,
                        tactic_offset,
                        scope_end: None,
                    });
            }
            Ok::<_, ClickError>(())
        })?;
        result?;
        let proof = if plan.trace.is_some() {
            // Keep a distinct diagnostic node for the checked constructor case.
            // It carries no proof step and adds no premise or certificate rule.
            let proof = Self {
                node: Arc::new(ProofNode {
                    path_memo: Default::default(),
                    parent: Some(proof.node.clone()),
                    focused_branch: proof.focused_branch_id(),
                    depth: proof.node.depth,
                    split_branches: Vec::new(),
                    step: None,
                }),
                ..proof
            };
            crate::surface::proof_trace::record(
                crate::surface::proof_trace::trace_node_key(&proof.node),
                crate::surface::proof_trace::TraceStep {
                    header: format!(
                        "{}: match ({}::{} arm)",
                        self.site().path().unwrap_or_else(|| "checked match".into()),
                        arm.type_name,
                        arm.variant
                    ),
                    source_tactic_path: self.site().source_tactic_path(),
                    call_source: None,
                    facts: vec![
                        proof.checked_trace_fact(
                            plan.partition
                                .case_fact(plan.case_indices[index])
                                .expect("checked constructor case")
                                .clone(),
                        ),
                    ],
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
            proof
        } else {
            proof
        };
        Ok(proof)
    }

    pub(in crate::surface::proof) fn leave_execution_match_arm(
        &self,
        plan: &ExecutionMatchPlan,
    ) -> Result<Self, ClickError> {
        self.leave_execution_match_arm_keeping(plan, false)
    }

    /// Leaves an arm that the implicit tail opened at a Rust `match` and ran
    /// to function exit. The arm's binders stay in scope on its finished path,
    /// as its case fact does, so the closer at function exit can cite that
    /// fact.
    pub(in crate::surface::proof) fn leave_terminal_execution_match_arm(
        &self,
        plan: &ExecutionMatchPlan,
    ) -> Result<Self, ClickError> {
        self.leave_execution_match_arm_keeping(plan, true)
    }

    fn leave_execution_match_arm_keeping(
        &self,
        plan: &ExecutionMatchPlan,
        keep_binders: bool,
    ) -> Result<Self, ClickError> {
        let scope = self.state.locals().values.clone();
        let (proof, result) = self.clone().edit_execution_presentation(|presentation| {
            let suffix = presentation
                .post_execution_tactics
                .suffix_since(&plan.deferred_base)
                .ok_or("match arm lost its deferred-tactic prefix")?;
            let mut deferred = plan.deferred_base.clone();
            for mut tactic in suffix {
                attach_arm_lexical_scope(&mut tactic, &scope);
                deferred.push(tactic);
            }
            presentation.post_execution_tactics = deferred;
            Ok::<_, &'static str>(())
        })?;
        result.map_err(|message| self.step_error(message))?;
        let mut locals = plan.parent_locals.clone();
        if keep_binders {
            // A binder no other arm also names stays bound on the finished
            // paths: each such name has one value, its own arm's.
            let mut arms_naming = BTreeMap::<&str, usize>::new();
            for arm in &plan.source.arms {
                for name in &arm.bindings {
                    *arms_naming.entry(name.as_str()).or_default() += 1;
                }
            }
            for (arm, bindings) in plan.source.arms.iter().zip(&plan.bindings) {
                for name in &arm.bindings {
                    if arms_naming[name.as_str()] == 1
                        && let Some(value) = bindings.get(name)
                    {
                        locals.set_values(locals.values.with_inserted(name.clone(), value.clone()));
                    }
                }
            }
        }
        locals.next_choice_variable = locals
            .next_choice_variable
            .max(self.state.locals().next_choice_variable);
        let proof = if plan.has_sole_live_case() {
            // A sole live arm runs on the parent frontier, so unlike any
            // joined arm it never passed through merge_terminal_execution_join.
            // Restore the same outer routing scope here: case evidence is
            // retained in the trace, not added to the whole function's
            // contract requirements.
            proof
                .edit_execution_presentation(|presentation| {
                    presentation.case_assumptions = plan.entry_cases.clone();
                })?
                .0
        } else {
            proof
        };
        Ok(proof.with_kernel_state(proof.state.with_locals(locals)))
    }

    pub(in crate::surface::proof) fn record_execution_match_arm_trace(
        &self,
        plan: &ExecutionMatchPlan,
        index: usize,
        marker: &ProofCheckpoint<'a>,
    ) {
        if let Some(trace) = &plan.trace {
            let arm = &plan.source.arms[index];
            trace.borrow_mut().arms[index] = Some(crate::surface::proof_trace::TraceMatchArm {
                names: Box::new(self.diagnostic_state()),
                name: format!("{}::{}", arm.type_name, arm.variant),
                fact: self.checked_trace_fact(
                    plan.partition
                        .case_fact(plan.case_indices[index])
                        .expect("checked constructor case")
                        .clone(),
                ),
                lineage: trace_arm_lineage(&self.node, &marker.node, self.focused_branch_id()),
                _retained: Box::new(self.node.clone()),
            });
        }
    }

    pub(in crate::surface::proof) fn finish_refuted_execution_match(
        &self,
        plan: &ExecutionMatchPlan,
    ) -> Result<Self, ClickError> {
        let view = self.execution_view()?;
        let state = self
            .state
            .finish_refuted_frontier(
                Some(&plan.partition),
                view.context.function,
                view.context.arguments,
            )
            .map_err(|message| self.step_error(message))?;
        Ok(self.with_kernel_state(state))
    }

    pub(in crate::surface::proof) fn finish_execution_match(
        &self,
        marker: &ProofCheckpoint<'a>,
        source: &ProofMatch,
        proofs: Vec<ProofCertificate>,
        trace: Option<crate::surface::proof_trace::TraceMatch>,
    ) -> Result<Self, ClickError> {
        self.finish_execution_match_with_continuation(marker, source, proofs, trace, None, &[])
    }

    pub(in crate::surface::proof) fn finish_execution_match_with_continuation(
        &self,
        marker: &ProofCheckpoint<'a>,
        source: &ProofMatch,
        proofs: Vec<ProofCertificate>,
        trace: Option<crate::surface::proof_trace::TraceMatch>,
        continuation: Option<ProofCertificate>,
        finished: &[usize],
    ) -> Result<Self, ClickError> {
        if self.focused_branch_id() != marker.node.focused_branch
            || proofs.len() != source.arms.len()
        {
            return Err(
                self.step_error("match did not rejoin its exact parent and constructor family")
            );
        }
        let mut step = source.certificate_step(source.ensuring.clone(), proofs);
        if let ProofStep::Match {
            arms,
            continuation: target,
            ..
        } = &mut step
        {
            *target = continuation.map(Box::new);
            for &index in finished {
                arms[index].leaves_join = true;
            }
        }
        let successor = self.record_checked_dispatch(marker, step)?;
        if let Some(trace) = trace {
            crate::surface::proof_trace::record_match(
                crate::surface::proof_trace::trace_node_key(&successor.node),
                trace,
            );
        }
        Ok(successor)
    }

    /// Retain arm prefixes separately from the continuation that reaches
    /// the maintenance boundary. The routing entry adds no proof premise.
    pub(in crate::surface::proof) fn retain_preservation_match_continuation(
        mut self,
        record: &ExecutionProofCaseSplit<'a>,
        plan: &ExecutionMatchPlan,
        continuing: &[usize],
        certificates: Vec<Option<ProofCertificate>>,
        source_index: usize,
    ) -> Result<Self, ClickError> {
        if self.focused_branch_id() != record.arm_branches[1]
            || certificates.len() != plan.source.arms.len()
        {
            return Err(self.step_error("match continuation lost its checked group"));
        }
        self.node = record.marker.node.clone();
        let tactic_offset = self.path_step_count()?;
        let condition = plan.condition(continuing);
        let (proof, ()) = self.edit_execution_presentation(|presentation| {
            presentation.case_assumptions.push(CaseAssumption {
                loop_guard: None,
                disjunction_arm: None,
                tactic_index: source_index,
                condition: condition.clone(),
                value: true,
                fact: None,
                match_arm: Some(ProofMatchArmCase {
                    source: plan.arm_case_source.clone(),
                    destination: ProofMatchDestination::Continuation(certificates.into()),
                }),
            });
            presentation
                .surface_record
                .path_choices
                .push(SurfacePathChoice {
                    occurrence: source_index,
                    selector: SurfacePathSelector::Proposition(condition),
                    value: true,
                    tactic_offset,
                    scope_end: None,
                });
        })?;
        Ok(proof)
    }

    pub(in crate::surface::proof) fn enter_dispatch_case(
        &self,
        partition: Arc<CheckedProofCasePartition>,
        index: usize,
        surface: &SyntaxProposition,
    ) -> Result<Self, ClickError> {
        let fact = partition
            .case_fact(index)
            .expect("indexed dispatch case")
            .clone();
        let state = self
            .state
            .enter_dispatch_case(partition, index)
            .map_err(|error| self.step_error(error))?;
        let (proof, recorded) =
            self.with_kernel_state(state)
                .edit_execution_presentation(|presentation| {
                    presentation
                        .surface_propositions
                        .record_lowering(surface, &fact)
                })?;
        recorded?;
        Ok(proof)
    }

    pub(in crate::surface::proof) fn record_checked_dispatch(
        &self,
        marker: &ProofCheckpoint<'a>,
        step: ProofStep,
    ) -> Result<Self, ClickError> {
        if self.focused_branch_id() != marker.node.focused_branch {
            return Err(self.step_error("dispatch lost its parent branch"));
        }
        Ok(Self {
            site: self.site.clone(),
            context: marker.context.clone(),
            state: self.state.clone(),
            node: ProofNode::step_child(&marker.node, self.focused_branch_id(), Arc::new(step)),
        })
    }

    pub(in crate::surface::proof) fn merge_checked_cases(
        &self,
        children: [Self; 2],
        condition: SyntaxProposition,
        ensuring: Option<&[ProofAssertion]>,
    ) -> Result<Self, ClickError> {
        let marker = self.checkpoint();
        let (mut split, record) = self.split_execution_match_group(condition)?;
        let terminal = children[0].is_at_function_exit();
        for (index, child) in children.into_iter().enumerate() {
            let certificate = child.certificate_since(&marker)?;
            let mut execution = child
                .execution()
                .ok_or_else(|| self.step_error("case lost its execution state"))?
                .clone();
            if terminal {
                execution
                    .presentation
                    .branch_decisions
                    .record_route(record.route, index == 0);
                for evidence in execution.presentation.outcome_evidence.iter_mut() {
                    evidence
                        .branch_decisions
                        .record_route(record.route, index == 0);
                }
            }
            let focused = split.focus_execution_if_arm(&record, index == 0)?;
            let state = focused
                .state
                .publish_checked_frontier_transition(
                    child.facts().clone(),
                    execution,
                    Vec::new(),
                    Vec::new(),
                )
                .map_err(|_| self.step_error("case lost its parent frontier"))?;
            split = focused.with_kernel_state(state);
            for step in certificate.into_steps() {
                split.node =
                    ProofNode::step_child(&split.node, split.focused_branch_id(), Arc::new(step));
            }
        }
        if terminal {
            split.join_focused_execution_if_terminal(&record)
        } else {
            split
                .join_focused_execution_if_interface(&record, ensuring.unwrap_or_default().to_vec())
        }
    }

    pub(in crate::surface::proof) fn split_execution_match_group(
        &self,
        condition: SyntaxProposition,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        let branch = self
            .focused_branch()
            .ok_or_else(|| self.step_error("match requires an open frontier"))?;
        let execution = branch
            .state
            .execution
            .clone()
            .ok_or_else(|| self.step_error("match requires execution state"))?;
        let route = new_terminal_execution_route()?;
        let presentations = [true, false].map(|value| {
            let mut presentation = execution.presentation.clone();
            presentation.branch_decisions.record_route(route, value);
            presentation
        });
        let (state, split, ids, path_facts) = self
            .state
            .split_frontier_match_group(presentations)
            .map_err(|_| self.step_error("match requires an execution frontier"))?
            .into_parts_with_facts();
        let base_executions = ids.map(|id| {
            state
                .open_branches()
                .get(id)
                .and_then(|branch| branch.state.execution.clone())
                .expect("a match group split retains each arm's execution")
        });
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::marker(&self.node, self.focused_branch_id(), ids.to_vec()),
        };
        let record = Box::new(ExecutionProofCaseSplitData {
            marker: successor.checkpoint(),
            route,
            split,
            arm_branches: ids,
            case_condition: ProofCaseCondition::If(condition),
            base_facts: [branch.state.facts.clone(), branch.state.facts.clone()],
            base_executions,
            path_facts,
            common_facts: branch.state.facts.clone(),
            parent_locals: self.state.locals().clone(),
            execution_start_state: execution
                .core
                .frontier
                .execution_start_state(&execution.core.state)
                .clone(),
            parent_execution: execution,
        });
        Ok((successor, record))
    }
}

/// Pure matches reduce to constructor implications, not execution partitions.
pub(in crate::surface::proof) struct PureMatchPlan {
    source: Arc<ProofMatch>,
    presentation: PropositionPresentation,
    locals: ProofLocals,
    site: ProofStepSite,
    induction_case: bool,
    fixed_state_frontier: bool,
    join: Option<
        crate::kernel::proof::PropositionMatchSplit<ProofLocals, Obligation, ExecutionProofState>,
    >,
}

impl PureMatchPlan {
    pub(in crate::surface::proof) fn joining_arms(&self) -> Option<&[BranchId]> {
        self.join.as_ref().map(|record| record.branches())
    }
}

impl<'a> Proof<'a> {
    pub(in crate::surface::proof) fn prepare_pure_match(
        &self,
        source: &Arc<ProofMatch>,
        joining: bool,
    ) -> Result<(Self, PureMatchPlan), ClickError> {
        if source.ensuring.is_some() {
            return Err(self.step_error(
                "pure proof `match` proves the current goal and does not take `ensuring`",
            ));
        }
        let (value, order, induction_case) = if let Some(outcome) = self.focused_outcome_data() {
            let execution = self.execution().ok_or_else(|| {
                self.step_error("a proposition match at return lost its execution state")
            })?;
            let value = self.outcome_match_scrutinee(
                source,
                &outcome.core.state,
                self.facts(),
                &execution.presentation.recorded_states,
            )?;
            let order = self.match_case_indices(source, &value, outcome.core.state.locals())?;
            (value, order, false)
        } else if let ProofContext::FixedState(context) = self.context.as_ref() {
            let frame = context.fixed_state;
            let value = self.outcome_match_scrutinee(
                source,
                frame.state,
                self.facts(),
                frame.recorded_states,
            )?;
            let order = self.match_case_indices(source, &value, frame.state.locals())?;
            (value, order, false)
        } else {
            let ProofContext::Pure(context) = self.context.as_ref() else {
                return Err(self.step_error("this match requires a pure proposition proof"));
            };
            let value = self.capture_pure_algebraic_value(&source.scrutinee)?;
            let variants = &value.algebraic_type.variants;
            let indices: BTreeMap<_, _> = variants
                .iter()
                .enumerate()
                .map(|(index, variant)| (variant.name.as_str(), index))
                .collect();
            let mut seen = BTreeSet::new();
            let mut order = Vec::new();
            for arm in &source.arms {
                if arm.type_name != value.algebraic_type.name {
                    return Err(self.step_error("proof `match` pattern has the wrong datatype"));
                }
                let Some(&index) = indices.get(arm.variant.as_str()) else {
                    return Err(self.step_error("proof `match` names an unknown constructor"));
                };
                if !seen.insert(index) {
                    return Err(self.step_error("proof `match` repeats a constructor"));
                }
                if arm.bindings.len() != variants[index].fields.len() {
                    return Err(
                        self.step_error("proof `match` pattern has the wrong number of fields")
                    );
                }
                let mut bindings = BTreeSet::new();
                for name in &arm.bindings {
                    if !bindings.insert(name)
                        || (self.state().locals().induction_active
                            && context
                                .induction_setup
                                .as_ref()
                                .is_some_and(|setup| setup.hypothesis == *name))
                        || self.state.locals().values.contains_key(name)
                        || context.theorem_context.values.contains_key(name)
                        || context.theorem_context.integer_values.contains_key(name)
                        || context
                            .theorem_context
                            .declaration_bindings
                            .contains_key(name)
                        || self
                            .structural_induction_setup()
                            .is_some_and(|setup| setup.algebraic_values.contains_key(name))
                    {
                        return Err(
                            self.step_error(format!("match binding `{name}` is already in scope"))
                        );
                    }
                }
                order.push(index);
            }
            let induction_case = self.state().locals().induction_active
                && context
                    .induction_setup
                    .as_ref()
                    .is_some_and(|setup| setup.structural_root.as_ref() == Some(&value));
            (value, order, induction_case)
        };
        let fixed_state_frontier = joining && self.is_fixed_state_frontier();
        let presentation = match self.focused_obligation() {
            Some(Obligation::Proposition(goal)) => goal.presentation.clone(),
            Some(Obligation::Frontier(_)) if fixed_state_frontier => {
                PropositionPresentation::default()
            }
            _ => return Err(self.step_error("pure match requires a proposition goal")),
        };
        let (state, join) = if joining {
            let (state, record) = self
                .state
                .split_proposition_match(
                    &value,
                    &order,
                    fixed_state_frontier.then(|| presentation.clone()),
                )
                .map_err(|message| self.step_error(message))?;
            (state, Some(record))
        } else {
            (
                self.state
                    .refine_proposition_algebraic_match(&value, &order)
                    .map_err(|message| self.step_error(message))?,
                None,
            )
        };
        // The match opens the same marker as an execution match, recording
        // the branch it runs on: a checkpoint of the incoming node would name
        // the branch of its last step, which after an `if` arm is a sibling.
        Ok((
            self.begin_execution_match().with_kernel_state(state),
            PureMatchPlan {
                source: source.clone(),
                presentation,
                locals: self.state.locals().clone(),
                site: self.site.clone(),
                induction_case,
                fixed_state_frontier,
                join,
            },
        ))
    }

    pub(in crate::surface::proof) fn join_pure_match_arms(
        &self,
        plan: &PureMatchPlan,
        root: &Self,
        common: impl IntoIterator<Item = (Proposition, SyntaxProposition)>,
    ) -> Result<Self, ClickError> {
        let record = plan
            .join
            .as_ref()
            .ok_or_else(|| self.step_error("constructor arms lost their checked split"))?;
        let common = common
            .into_iter()
            .filter(|(fact, surface)| root.join_fact_in_scope(fact, surface))
            .collect::<Vec<_>>();
        let mut state = self
            .state
            .join_proposition_match(
                record,
                common.iter().map(|(fact, _)| fact.clone()).collect(),
            )
            .map_err(|message| root.step_error(message))?;
        let mut locals = state.locals().clone();
        locals.next_choice_variable = locals
            .next_choice_variable
            .max(self.state.locals().next_choice_variable);
        state = state.with_locals(locals);
        let mut joined = self.with_kernel_state(state);
        for (fact, surface) in common {
            joined = joined.with_local_surface_fact(&surface, &fact)?;
        }
        Ok(joined)
    }

    pub(in crate::surface::proof) fn split_pure_match_group(
        &self,
    ) -> Result<(Self, SplitId, [BranchId; 2]), ClickError> {
        let (state, split, ids) = self
            .state
            .split_proposition_both(|parent, _| parent.clone())
            .map_err(|message| self.step_error(message))?
            .into_parts();
        Ok((
            Self {
                node: ProofNode::marker(&self.node, self.focused_branch_id(), ids.to_vec()),
                ..self.with_kernel_state(state)
            },
            split,
            ids,
        ))
    }

    pub(in crate::surface::proof) fn enter_pure_match_case(
        &self,
        plan: &PureMatchPlan,
        index: usize,
    ) -> Result<(Self, Option<Proposition>), ClickError> {
        let mut proof = self
            .with_kernel_state(self.state.with_locals(plan.locals.clone()))
            .at_site(&plan.site);
        for name in &plan.source.arms[index].bindings {
            let sort = match proof.proposition_goal("match field requires a universal goal")? {
                Proposition::ForAll { sort, .. } => sort.clone(),
                _ => return Err(proof.step_error("match field requires a universal goal")),
            };
            let mut witness = None;
            let state = proof
                .state
                .apply_intro(|presentation, introduction, _| {
                    if let PropositionIntroduction::Universal { variable, .. } = introduction {
                        witness = Some(variable);
                    }
                    presentation.clone()
                })
                .map_err(|_| proof.step_error("could not introduce a fresh match field"))?;
            let variable = witness.expect("kernel introduced the checked universal");
            let mut locals = state.locals().clone();
            let expression = match sort {
                Sort::Algebraic(algebraic_type) => {
                    locals.set_algebraic_values(locals.algebraic_values.with_inserted(
                        name.clone(),
                        crate::kernel::SpecAlgebraicExpression {
                            algebraic_type,
                            node: crate::kernel::SpecAlgebraicExpressionNode::Variable(variable),
                        },
                    ));
                    SyntaxTerm::Binding(name.clone())
                }
                Sort::Integer => {
                    locals.set_integer_values(locals.integer_values.with_inserted(
                        name.clone(),
                        crate::kernel::SpecIntegerExpression::Term(
                            crate::kernel::IntegerTerm::var(variable).into(),
                        ),
                    ));
                    SyntaxTerm::Binding(name.clone())
                }
                Sort::ProgramObjectPointer(interface_type, class) => {
                    SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        crate::kernel::symbolic_call_result(interface_type, variable)
                            .with_pointer_object_class(Some(class)),
                    ))
                }
                Sort::ProgramPointer(interface_type) => {
                    SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        crate::kernel::symbolic_call_result(interface_type, variable),
                    ))
                }
                Sort::ProgramInt32 => SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    crate::kernel::symbolic_call_result(ProgramType::Int32, variable),
                )),
                Sort::ProgramInt64 => SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    crate::kernel::symbolic_call_result(ProgramType::Int64, variable),
                )),
                _ => return Err(proof.step_error("unsupported match field sort")),
            };
            locals.set_values(locals.values.with_inserted(name.clone(), expression));
            proof = proof.with_kernel_state(state.with_locals(locals));
        }
        let mut constructor_equation = None;
        let state = proof
            .state
            .apply_intro(|_, introduction, introduced| {
                assert!(matches!(introduction, PropositionIntroduction::Implication));
                // Induction setup and goal refinement publish their own fact deltas.
                // Save the equation from the introduction that actually added it.
                constructor_equation = introduced.cloned();
                plan.presentation.clone()
            })
            .map_err(|_| {
                proof.step_error("could not introduce the checked constructor equation")
            })?;
        let state = if plan.fixed_state_frontier {
            state
                .replace_focused_obligation(Obligation::Frontier(FrontierObligation))
                .map_err(|_| proof.step_error("constructor case lost its fact frontier"))?
        } else {
            state
        };
        let mut entered = proof.with_kernel_state(state);
        if plan.induction_case {
            entered = entered.enter_structural_induction_case(
                &plan.source.scrutinee,
                &plan.source.arms[index],
            )?;
            entered = entered.refine_structural_case_goal(
                &plan.source.scrutinee,
                &plan.source.arms[index],
                false,
            )?;
        }
        entered.node = ProofNode::marker(
            &proof.node,
            proof.focused_branch_id(),
            vec![proof.focused_branch_id()],
        );
        // Retain the constructor equation before running the arm, so even a
        // rejected first tactic has the checked case in its failure trace.
        if let (Some(mut trace), Some(equation)) = (
            proof.new_pure_match_trace(&plan.source),
            constructor_equation.as_ref(),
        ) {
            let marker = entered.checkpoint();
            trace.arms[index] = Some(entered.pure_match_arm_trace(
                &entered,
                &marker,
                &plan.source,
                index,
                equation,
            ));
            crate::surface::proof_trace::record_match(
                crate::surface::proof_trace::trace_node_key(&entered.node),
                trace,
            );
        }
        Ok((entered, constructor_equation))
    }

    /// A nullary equation has no arm-local payload names and can be stated
    /// at the join when it is shared by the continuing arms.
    pub(in crate::surface::proof) fn nullary_match_case_spelling(
        source: &SyntaxTerm,
        pattern: &ProofInductionArm,
        equation: &Proposition,
    ) -> Option<SyntaxProposition> {
        if !pattern.bindings.is_empty() {
            return None;
        }
        let Proposition::Equal(_, Term::Algebraic(constructor)) = equation else {
            return None;
        };
        let constructor_type = &constructor.old_form().algebraic_type;
        let arguments = constructor_type
            .arguments
            .iter()
            .map(super::super::pure_theorems::click_type_from_algebraic_value_type)
            .collect::<Result<_, _>>()
            .ok()?;
        Some(SyntaxProposition::Comparison {
            left: source.clone(),
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::AlgebraicConstructor {
                algebraic_type: AlgebraicTypeApplication {
                    rigid: false,
                    name: constructor_type.name.clone(),
                    arguments,
                },
                variant: pattern.variant.clone(),
                arguments: Vec::new(),
            },
        })
    }

    pub(in crate::surface::proof) fn leave_pure_match_case(
        &self,
        plan: &PureMatchPlan,
        index: usize,
    ) -> Result<Self, ClickError> {
        if !self.uses_structural_induction() {
            return Ok(self.with_kernel_state(self.state.with_locals(plan.locals.clone())));
        }
        let proof = if plan.induction_case {
            self.refine_structural_case_goal(
                &plan.source.scrutinee,
                &plan.source.arms[index],
                true,
            )?
        } else {
            self.clone()
        };
        let mut locals = plan.locals.clone();
        let mut values = PersistentBinderMap::default();
        let mut algebraic = PersistentBinderMap::default();
        let mut integers = PersistentBinderMap::default();
        for name in &plan.source.arms[index].bindings {
            if let Some(value) = proof.state().locals().values.get(name) {
                values.insert(name.clone(), value.clone());
            }
            if let Some(value) = proof.local_algebraic_values().get(name) {
                algebraic.insert(name.clone(), value.clone());
                locals
                    .retained_match_algebraic
                    .insert(name.clone(), value.clone());
            }
            if let Some(value) = proof.local_integer_values().get(name) {
                integers.insert(name.clone(), value.clone());
                locals
                    .retained_match_integers
                    .insert(name.clone(), value.clone());
            }
        }
        locals
            .value_names
            .update_values(&PersistentBinderMap::default(), &values);
        locals
            .value_names
            .update_algebraics(&PersistentBinderMap::default(), &algebraic);
        locals
            .value_names
            .update_integers(&PersistentBinderMap::default(), &integers);
        Ok(proof.with_kernel_state(proof.state.with_locals(locals)))
    }
}

impl<'a> Proof<'a> {
    pub(in crate::surface::proof) fn new_pure_match_trace(
        &self,
        source: &ProofMatch,
    ) -> Option<crate::surface::proof_trace::TraceMatch> {
        crate::surface::proof_trace::enabled_for(self.claim_label()).then(|| {
            crate::surface::proof_trace::TraceMatch {
                header: format!(
                    "{}: match",
                    self.site().path().unwrap_or_else(|| "checked match".into())
                ),
                source_tactic_path: self.site().source_tactic_path(),
                arms: (0..source.arms.len()).map(|_| None).collect(),
            }
        })
    }

    pub(in crate::surface::proof) fn pure_match_arm_trace(
        &self,
        entered: &Self,
        marker: &ProofCheckpoint<'a>,
        source: &ProofMatch,
        index: usize,
        constructor_equation: &Proposition,
    ) -> crate::surface::proof_trace::TraceMatchArm {
        crate::surface::proof_trace::TraceMatchArm {
            names: Box::new(entered.diagnostic_state()),
            name: format!(
                "{}::{}",
                source.arms[index].type_name, source.arms[index].variant
            ),
            fact: entered.checked_trace_fact(constructor_equation.clone()),
            lineage: trace_arm_lineage(&self.node, &marker.node, self.focused_branch_id()),
            _retained: Box::new(self.node.clone()),
        }
    }
}
