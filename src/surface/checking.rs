use super::diagnostics::*;
use super::*;
use crate::kernel::StoredConditionTerm;
use crate::surface::proof_diagnostics::render::render_resource_fact_diagnostic;

mod arithmetic_engine;
mod contract_evaluation;
mod integer_affine_planner;
mod integer_refutation_planner;
mod normalization;
mod predicates;
mod segments;
mod signed_arithmetic_planner;
mod simplex;
mod special_arithmetic_planner;
pub(super) use arithmetic_engine::*;
pub(super) use contract_evaluation::*;
pub(super) use integer_refutation_planner::*;
pub(super) use normalization::*;
pub(super) use predicates::*;
pub(super) use segments::*;
#[allow(unused_imports)]
pub(super) use signed_arithmetic_planner::*;
pub(super) use special_arithmetic_planner::*;

/// Exact resource production evidence for one claim in one checked execution.
/// Fields are private to the checker; presentation syntax cannot create it.
#[derive(Clone)]
pub(super) struct CheckedResourceClaim<'e> {
    execution: &'e CheckedFunctionExecution,
    path_index: usize,
    key: FunctionContractClaimKey,
    returned_resources: crate::kernel::ResourceContext,
    deferred_guard: bool,
}

impl CheckedResourceClaim<'_> {
    pub(super) fn inactive(
        execution: &CheckedFunctionExecution,
        path_index: usize,
        key: FunctionContractClaimKey,
    ) -> CheckedResourceClaim<'_> {
        CheckedResourceClaim {
            execution,
            path_index,
            key,
            returned_resources: crate::kernel::ResourceContext::new(),
            deferred_guard: false,
        }
    }

    pub(super) fn deferred(
        execution: &CheckedFunctionExecution,
        path_index: usize,
        key: FunctionContractClaimKey,
    ) -> CheckedResourceClaim<'_> {
        CheckedResourceClaim {
            execution,
            path_index,
            key,
            returned_resources: crate::kernel::ResourceContext::new(),
            deferred_guard: true,
        }
    }

    pub(super) fn matches(
        &self,
        execution: &CheckedFunctionExecution,
        path_index: usize,
        key: &FunctionContractClaimKey,
    ) -> bool {
        std::ptr::eq(self.execution, execution) && self.path_index == path_index && &self.key == key
    }
    pub(super) fn claim_key(&self) -> &FunctionContractClaimKey {
        &self.key
    }
    pub(super) fn path_index(&self) -> usize {
        self.path_index
    }
    pub(super) fn returned_resources(&self) -> &crate::kernel::ResourceContext {
        &self.returned_resources
    }
    pub(super) fn defers_resource_transition(&self) -> bool {
        self.deferred_guard
    }
}

/// A plain produced memory clause hands the caller initialized bytes, so the
/// function must have written every byte of it that holds a value. One that
/// only borrows `uninitialized(...)` memory must have written again what a
/// call it made took away, since its caller may have written there before. The
/// first range it has not, rendered for a diagnostic.
fn returned_range_left_uninitialized(
    function: &crate::kernel::ProgramFunction,
    borrowed: bool,
    resource: &ResourceClause,
    expected: &[ResourceFact],
    parameter_binding: ParameterBinding<'_>,
    [entry_state, post_state]: [&ExecutionState; 2],
    assumptions: &PureFactContext,
) -> Option<String> {
    let segments = match resource {
        ResourceClause::OwnMemory(segment) => std::slice::from_ref(segment),
        ResourceClause::MemoryAggregate { segments, .. } => segments.as_slice(),
        _ => return None,
    };
    let unwritten = segments.iter().any(ContractSegment::is_uninitialized);
    if unwritten
        && !(borrowed
            && function
                .contract_interface()
                .borrows_memory_its_caller_may_have_written())
    {
        return None;
    }
    expected.iter().enumerate().find_map(|(index, fact)| {
        let Resource::Memory(range) = fact.resource() else {
            return None;
        };
        let segment = (expected.len() == segments.len()).then(|| &segments[index]);
        let runs = segment.and_then(|segment| {
            crate::surface::lowering::contract_segment_value_runs(
                parameter_binding.parameters,
                segment,
            )
        });
        let initialized = if unwritten {
            crate::kernel::borrowed_range_keeps_initialization(
                entry_state,
                post_state,
                range,
                runs.as_deref(),
                assumptions,
            )
        } else {
            let padding = segment.and_then(crate::surface::lowering::contract_segment_padding);
            crate::kernel::returned_range_is_initialized(
                entry_state,
                post_state,
                range,
                runs.as_deref(),
                padding.as_ref(),
                assumptions,
            )
        };
        (!initialized).then(|| {
            let rendered = render_resource_fact_diagnostic(fact, parameter_binding);
            let range = rendered.strip_prefix("owns ").unwrap_or(&rendered);
            if unwritten {
                format!("uninitialized({range})")
            } else {
                range.to_owned()
            }
        })
    })
}

pub(super) fn prove_ensure_resource<'e>(
    checked_execution: &'e CheckedFunctionExecution,
    claim_key: FunctionContractClaimKey,
    claim_label: &str,
    path_index: usize,
    // Read only to describe a failure: a path's merged facts are its whole
    // history, so a claim that holds does not build them.
    execution_pure_facts: impl Fn() -> crate::kernel::ExecutionFacts,
    available_pure_facts: &(impl PropositionSource + ?Sized),
    resource: &ResourceClause,
    borrowed: bool,
    parameter_binding: ParameterBinding<'_>,
    pre_state: &ExecutionState,
    entry_state: &ExecutionState,
    outcome: &FunctionOutcome,
    guard_active: Option<bool>,
    guard_deferred: bool,
    definitions: Option<SpecDefinitions<'_>>,
) -> Result<CheckedResourceClaim<'e>, ClickError> {
    // Post-return resource folds can extend the checked path before final
    // contract certification. The outcome proof supplies the returning state,
    // and the original artifact supplies the path identity.
    if checked_execution.paths().get(path_index).is_none() {
        return Err(
            ClickError::new("resource claim has no checked execution path")
                .with_kind(ClickErrorKind::Internal),
        );
    }
    let mut requirement = None;
    let checked = (|| {
        let (result, post_state) = match outcome {
            FunctionOutcome::Return { value, state } => (value, state),
            FunctionOutcome::Throw { value, state } if borrowed => (value, state),
            _ => {
                let (kind, refusal) = match outcome {
                    FunctionOutcome::UndefinedBehavior(kind) => (
                        crate::surface::diagnostics::undefined_behavior_refusal_kind(kind),
                        ProofRefusal::Tactic,
                    ),
                    FunctionOutcome::RuntimeError(error) => (
                        crate::surface::diagnostics::runtime_refusal_kind(error),
                        crate::surface::diagnostics::runtime_proof_refusal(error),
                    ),
                    FunctionOutcome::Throw { .. } => {
                        (ClickErrorKind::Proof, ProofRefusal::IncompleteProof)
                    }
                    _ => (ClickErrorKind::Internal, ProofRefusal::IncompleteProof),
                };
                return Err(ClickError::new(format!(
                    "`{claim_label}` failed on path {path_index}: {}\n{}",
                    describe_function_outcome(outcome, parameter_binding),
                    describe_proof_context(
                        &available_pure_facts
                            .propositions()
                            .cloned()
                            .collect::<Vec<_>>(),
                        pre_state.resources().facts(),
                        parameter_binding,
                        &execution_pure_facts()
                    )
                ))
                .with_kind(kind)
                .with_proof_refusal(refusal));
            }
        };
        if guard_active == Some(false) {
            return Ok(CheckedResourceClaim::inactive(
                checked_execution,
                path_index,
                claim_key,
            ));
        }
        if guard_deferred && guard_active.is_none() {
            return Ok(CheckedResourceClaim::deferred(
                checked_execution,
                path_index,
                claim_key,
            ));
        }
        // A borrowed resource is returned as it was lent: its clause is read at
        // entry, where address expressions still see the caller's values.
        let clause_state = if borrowed && !matches!(resource, ResourceClause::Named { .. }) {
            pre_state
        } else {
            post_state
        };
        let assumptions = assumptions_from_propositions(available_pure_facts);
        let lower_at = |clause_state: &ExecutionState| {
            lower_resource_clause_facts_at_state_with_result_and_entry(
                resource,
                parameter_binding,
                entry_state,
                clause_state,
                result,
                &assumptions,
                definitions,
            )
        };
        let expected = match lower_at(clause_state) {
            Ok(expected) => Ok(expected),
            Err(error) => {
                // A clause whose argument loads a cell inside a folded
                // field-bearing instance the function holds at this state reads
                // it through the cells that instance's unmatched body owns, as
                // the contract's clauses do everywhere else they are evaluated.
                // Views grant reads only; nothing is opened.
                let definitions = checked_execution
                    .function()
                    .composite_resource_definitions();
                let published = clause_state
                    .resources()
                    .facts()
                    .iter()
                    .flat_map(|fact| {
                        crate::kernel::unmatched_instance_body_views(
                            fact,
                            definitions,
                            clause_state,
                            &assumptions,
                        )
                    })
                    .collect::<Vec<_>>();
                if published.is_empty() {
                    Err(error)
                } else {
                    let published_state = clause_state.clone().with_resource_context(
                        clause_state
                            .resources()
                            .clone()
                            .unchecked_with_facts(published),
                    );
                    lower_at(&published_state).map_err(|_| error)
                }
            }
        }
        .map_err(|error| {
            error.with_context(format!(
                "could not evaluate returned resource `{}`",
                crate::surface::validation::describe_resource_clause(resource)
            ))
        })?;
        crate::kernel::check_produced_view_source(
            checked_execution.function(),
            &claim_key,
            entry_state,
            post_state,
            &expected,
            &assumptions,
        )
        .map_err(|error| {
            ClickError::new(crate::surface::diagnostics::describe_runtime_error(
                &error,
                parameter_binding,
            ))
        })?;
        if expected.iter().all(|expected| {
            post_state
                .resources()
                .satisfies_fact(expected, &assumptions)
        }) {
            if let Some(uninitialized) = returned_range_left_uninitialized(
                checked_execution.function(),
                borrowed,
                resource,
                &expected,
                parameter_binding,
                [entry_state, post_state],
                &assumptions,
            ) {
                if uninitialized.starts_with("uninitialized(") {
                    return Err(ClickError::new(format!(
                        "`{claim_label}` failed on path {path_index}: the function borrows `{uninitialized}`, and a call it made returned bytes of it unwritten that the function's caller may have written; write them again before returning"
                    )));
                }
                requirement = Some(uninitialized.clone());
                return Err(ClickError::new(format!(
                    "`{claim_label}` failed on path {path_index}: the function produces `{uninitialized}` as initialized memory, but has not initialized every byte of it; memory a function returns unwritten is produced as `uninitialized(...)`"
                )));
            }
            return Ok(CheckedResourceClaim {
                execution: checked_execution,
                path_index,
                key: claim_key,
                returned_resources: crate::kernel::ResourceContext::new_with_equalities(
                    &assumptions,
                )
                .unchecked_with_facts(expected.iter().cloned()),
                deferred_guard: false,
            });
        }
        if guard_deferred {
            return Ok(CheckedResourceClaim::deferred(
                checked_execution,
                path_index,
                claim_key,
            ));
        }
        let expected = expected
            .iter()
            .find(|expected| {
                !post_state
                    .resources()
                    .satisfies_fact(expected, &assumptions)
            })
            .expect("resource ensure has an unsatisfied fact");
        if matches!(
            resource,
            ResourceClause::OwnMemory(_)
                | ResourceClause::ViewMemory(_)
                | ResourceClause::MemoryAggregate { .. }
        ) {
            requirement = Some(render_resource_fact_diagnostic(expected, parameter_binding));
        }
        Err(ClickError::new(format!(
            "`{claim_label}` failed on path {path_index}: {}",
            describe_missing_resource_fact(
                expected,
                &available_pure_facts
                    .propositions()
                    .cloned()
                    .collect::<Vec<_>>(),
                post_state.resources().facts(),
                parameter_binding,
                &execution_pure_facts()
            )
        )))
    })();
    checked.map_err(|error: ClickError| {
        if borrowed {
            error
        } else {
            let requirement = requirement
                .unwrap_or_else(|| crate::surface::validation::describe_resource_clause(resource));
            let report = ClickError::new(format!(
                "{}\nRequires produces {requirement}",
                error.raw_summary()
            ));
            match error.proof_refusal() {
                Some(refusal) => report.with_proof_refusal(refusal),
                None => report,
            }
        }
    })
}

pub(super) fn evaluate_witness_tactic_value(
    witness: &ProofWitness,
    claim_label: &str,
    path_index: usize,
    tactic_index: usize,
    contract_environment: ContractEnvironment<'_>,
    pre_state: &ExecutionState,
    post_state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
    assumptions: &PureFactContext,
    spec_definitions: SpecDefinitions<'_>,
    recorded_states: &RecordedStates,
) -> Result<crate::kernel::ExecutionValue, ClickError> {
    let mut active_functions = BTreeSet::new();
    let value = evaluate_contract_expression_with_environment(
        contract_environment.values,
        contract_environment.array_refs,
        pre_state,
        post_state,
        result,
        assumptions,
        witness.value(),
        spec_definitions,
        recorded_states,
        &mut active_functions,
    )
    .map_err(|message| {
        ClickError::new(format!(
            "`witness` failed for `{claim_label}` path {path_index}, tactic {tactic_index}: could not evaluate witness value: {message}"
        ))
    })?;
    Ok(value)
}

pub(super) fn apply_witness_tactic(
    witness_value: crate::kernel::ExecutionValue,
    goal: Proposition,
    range: bool,
    claim_label: &str,
    path_index: usize,
    tactic_index: usize,
) -> Result<Proposition, ClickError> {
    let Proposition::Exists {
        name,
        var,
        sort,
        body,
    } = goal
    else {
        return Err(ClickError::new(format!(
            "`witness` failed for `{claim_label}` path {path_index}, tactic {tactic_index}: goal is not an existential proposition"
        )));
    };
    let wrong_type = |expected, actual| {
        ClickError::new(format!(
            "`witness` failed for `{claim_label}` path {path_index}, tactic {tactic_index}: witness `{}` has the wrong type: expected {}, got {}",
            name,
            describe_interface_type(InterfaceType::from(expected)),
            describe_interface_type(InterfaceType::from(actual)),
        ))
    };
    if let Some(format) = sort.machine_integer_type() {
        let numeric = crate::kernel::RetainedProgramValue::from(witness_value).numeric_value();
        let expected = format.program_type();
        let actual = numeric.program_type();
        let Some((carrier, word)) = numeric.value().written_machine() else {
            return Err(wrong_type(expected, actual));
        };
        if carrier != format || format.bits() == 128 && !format.accepts_wide_operand(word) {
            return Err(wrong_type(expected, actual));
        }
        let witness = crate::kernel::StoredMachineTerm::from_value(numeric.into_value())
            .expect("checked machine witness");
        let closed_witness = witness.operand_view().written_literal().is_some();
        let instantiated = substitute_int32_variable_in_proposition(&body, *var, witness);
        // A range needs the bounds separately even if they or the body
        // reduce to false. Its driver checks them before focusing the body.
        if !range
            && closed_witness
            && matches!(instantiated, Proposition::And(..))
            && has_false_closed_conjunct(&instantiated)
        {
            return Ok(Proposition::condition_is(
                StoredConditionTerm::constant(false),
                true,
            ));
        }
        return Ok(instantiated);
    }
    if let Sort::Pointer(domain) = &sort {
        let expected = domain.program_type();
        let Some(pointer) = witness_value.pointer() else {
            return Err(wrong_type(expected, witness_value.program_type()));
        };
        let value = ProgramValue::Pointer(pointer.clone());
        if !expected.accepts(&value) {
            return Err(wrong_type(expected, pointer.program_type()));
        }
        if domain.object_class().is_some() && !domain.accepts(pointer) {
            return Err(ClickError::new(
                "pointer witness lacks the required original object class",
            ));
        }
        return crate::kernel::substitute_pointer_value_in_proposition(&body, *var, pointer)
            .map_err(ClickError::new);
    }
    Err(ClickError::new(format!(
        "`witness` failed for `{claim_label}` path {path_index}, tactic {tactic_index}: unsupported existential witness sort for `{}`",
        name
    )))
}

/// Instantiating a conversion's domain can make a necessary guard false.
/// Keep the impossible obligation as `false` instead of retaining an
/// out-of-domain conversion that could not be written in the proof state.
/// Inspect only conjuncts and guards whose antecedent is literally true.
fn has_false_closed_conjunct(proposition: &Proposition) -> bool {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match proposition {
            Proposition::And(left, right) => pending.extend([right.as_ref(), left.as_ref()]),
            Proposition::Implies(premise, conclusion)
                if premise.literal_condition() == Some((true, true)) =>
            {
                pending.push(conclusion);
            }
            Proposition::ConditionIs(condition, expected) => {
                let view = condition.producer_view();
                let value = view.constant().or_else(|| {
                    let (_, _, operands) = view.comparison()?;
                    if operands
                        .iter()
                        .any(|operand| operand.written_literal().is_none())
                    {
                        return None;
                    }
                    crate::kernel::proof::fact_reasoning::trivial_condition_value(condition)
                });
                if value == Some(!expected) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}
