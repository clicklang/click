//! Drives ordinary proposition obligations before deferred outcome splits.
use super::*;
use crate::surface::proof::driver::{OutcomeSplitFailure, ProofDriver};
use crate::surface::proof::proof_object::{OutcomeBindings, OutcomeMatchInput};

/// Recover the actual edges of one continuing path. Only fixed-state
/// operations with a checked join are eligible. Private arms keep their
/// independent contract cursors and may perform arbitrary operations.
fn continuing_route(
    step: &DeferredPostExecutionTactic,
    decisions: &ExecutionBranchDecisions,
    route: &mut Vec<bool>,
) -> Option<()> {
    match &step.tactic {
        PostExecutionTactic::If {
            condition,
            disjunction: false,
            execution_route: None,
            then_tactics,
            else_tactics,
            ..
        } => {
            let value = decisions
                .value_for_key(condition, ExecutionBranchDecisions::key(condition))
                .ok()??;
            route.push(value);
            for child in (if value { then_tactics } else { else_tactics }).iter() {
                continuing_route(child, decisions, route)?;
            }
            Some(())
        }
        PostExecutionTactic::Have(_) | PostExecutionTactic::Apply(_) => Some(()),
        _ => None,
    }
}

/// Consume one checked join and the fixed-state facts before its successor.
/// The expansion cursor later places these certificates at their source sites.
fn advance_return_sequence(
    entry: Proof<'_>,
    pending: &[DeferredPostExecutionTactic],
    evidence: &mut OutcomeEvidence,
    statement_index: usize,
) -> Result<Vec<Proposition>, ClickError> {
    use crate::surface::proof::claim_proofs::{check_joined_return, check_return_step};
    use crate::surface::proof::driver::branching::interpret_sequence;
    let (first, rest) = pending.split_first().expect("a resumed join has a source");
    let routes = evidence
        .branch_decisions
        .joined
        .get(&first.source_index)
        .expect("resuming the recorded join");
    let (joined, selector) =
        check_joined_return(&entry.at_source_tactic(first.source_index), first, routes)?;
    let (end, certificates) = interpret_sequence(joined, rest, |state, step| {
        let (_origin, _timing) = crate::surface::proof::claim_proofs::time_return_step(
            state.claim_label().as_str(),
            step.tactic_index,
            step.source_index,
            &step.tactic,
            statement_index,
        );
        let before = state.checkpoint();
        let checked = check_return_step(
            state.at_source_tactic(step.source_index),
            &step.tactic,
            step.tactic_index,
            step.source_index,
        )?;
        let certificate = checked.certificate_since(&before)?;
        Ok((checked, Arc::new(certificate)))
    })?;
    let delta = end
        .facts()
        .introduced_since(entry.facts())
        .ok_or_else(|| entry.step_error("shared return sequence lost its fact root"))?;
    let decisions = &mut evidence.branch_decisions;
    decisions.checked_joins = decisions
        .checked_joins
        .with_inserted(first.source_index, selector);
    for (step, certificate) in rest.iter().zip(certificates) {
        decisions.sequence_steps = decisions
            .sequence_steps
            .with_inserted(step.source_index, certificate);
    }
    evidence.surface_propositions = end
        .focused_outcome_data()
        .ok_or_else(|| entry.step_error("shared return sequence lost its outcome"))?
        .surface_propositions
        .clone();
    Ok(delta)
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Partition each incoming outcome and report whether any produced
    /// more than one path. Refuting a different outcome cannot hide a fork.
    pub(in crate::surface::proof) fn split_outcome_paths(
        &self,
        split: &DeferredPostExecutionTactic,
    ) -> Result<ArmResult<(), (Proof<'a>, bool)>, OutcomeSplitFailure> {
        let driver_proof = self.proof;
        driver_proof.require_execution_frontier("post-execution case split")?;
        let ProofContext::Execution(context) = driver_proof.context.as_ref() else {
            return Err(driver_proof
                .step_error("post-execution case split requires an execution proof")
                .into());
        };
        let mut execution = driver_proof.execution().cloned().ok_or_else(|| {
            driver_proof.step_error("post-execution case split lost its execution frontier")
        })?;
        if !execution.core.frontier.is_at_function_exit() {
            return Err(driver_proof
                .step_error("post-execution case split requires function exit")
                .into());
        }
        let checked = execution
            .core
            .frontier
            .execution()
            .cloned()
            .ok_or_else(|| {
                driver_proof.step_error("post-execution case split has no checked execution paths")
            })?;
        let pre_state = execution
            .core
            .frontier
            .execution_start_state(&execution.core.state)
            .clone();
        let mut paths = Vec::with_capacity(checked.paths().len() * 2);
        let mut outcome_evidence = Vec::with_capacity(checked.paths().len() * 2);
        // The retained evidence traces fork with the candidates so they
        // stay zipped for completion; each forked copy records its arm.
        let mut evidence_plan = Vec::with_capacity(checked.paths().len());
        let mut nodes = Vec::new();
        let pending = execution
            .presentation
            .post_execution_tactics
            .suffix_since(&execution.presentation.partitioned_post_execution_tactics)
            .ok_or_else(|| driver_proof.step_error("deferred case proof lost its source prefix"))?;
        let split_root = outcome_case_region(std::slice::from_ref(split), None, &mut nodes)
            .ok_or_else(|| {
                driver_proof.step_error("post-execution case split is not a case split")
            })?;
        let mut incoming = checked.paths().iter().enumerate().filter_map(|(i, _)| {
            let evidence = execution.evidence_for_outcome(i);
            (!evidence.branch_decisions.departed).then_some(evidence)
        });
        let sole = incoming.next().filter(|_| incoming.next().is_none());
        let resumed = sole.as_ref().is_some_and(|ev| {
            pending.first().is_some_and(|first| {
                ev.branch_decisions
                    .joined
                    .get(&first.source_index)
                    .is_some()
            })
        });
        let root = if resumed {
            split_root
        } else {
            outcome_case_region(&pending, Some(split_root), &mut nodes)
                .expect("the new case follows the deferred prefix")
        };
        let ambient_delta = execution
            .presentation
            .outcome_fact_root
            .as_ref()
            .and_then(|root| driver_proof.facts().introduced_since(root));
        let mut forked = false;
        let mut continuing = None;
        let mut departures = Default::default();
        for (path_index, path) in checked.paths().iter().enumerate() {
            check_verification_deadline()?;
            let mut path_evidence = execution.evidence_for_outcome(path_index);
            if path_evidence.branch_decisions.departed {
                paths.push(path.clone());
                outcome_evidence.push(path_evidence);
                evidence_plan.push(OutcomeEvidenceFork::Keep);
                continue;
            }
            let retained = path_evidence
                .checked_leaf_facts
                .as_deref()
                .filter(|(candidate, _, _)| candidate.shares_record_with(path))
                .filter(|_| {
                    execution
                        .core
                        .pending_loop_return_pure_facts(path_index)
                        .is_none()
                })
                .zip(ambient_delta.as_ref())
                .map(|((_, facts, holds_effects), delta)| {
                    let mut facts = delta.iter().fold(facts.clone(), |facts, fact| {
                        facts.with_kernel_checked_fact(fact.clone())
                    });
                    if !holds_effects {
                        for effect in path.effect_facts() {
                            facts = facts.with_kernel_checked_fact(effect.proposition().clone());
                        }
                    }
                    (facts, true)
                });
            if retained.is_none() {
                path_evidence.checked_leaf_facts = None;
            }
            let (state, result, exception) = match path.outcome() {
                FunctionOutcome::Return { value, state } => {
                    (state, Some(FixedStateResult::Retained(value)), None)
                }
                FunctionOutcome::Throw { value, state } => (
                    state,
                    None,
                    Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        value.clone().into_native(),
                    ))),
                ),
                _ => {
                    paths.push(path.clone());
                    outcome_evidence.push(path_evidence);
                    continuing = Some(());
                    evidence_plan.push(OutcomeEvidenceFork::Keep);
                    continue;
                }
            };
            let outcome_bindings = |bindings: Option<&PersistentBinderMap<SyntaxTerm>>| {
                let bindings = bindings.unwrap_or(&driver_proof.state.locals().values);
                match &exception {
                    Some(exception) if !bindings.contains_key("exception") => {
                        bindings.with_inserted("exception", exception.clone())
                    }
                    _ => bindings.clone(),
                }
            };
            // A checked leaf retains its query root. Only new case facts
            // enter the push/pop buffer; legacy paths keep their full input.
            let mut path_facts = if retained.is_some() {
                Vec::new()
            } else {
                path.facts()
                    .iter()
                    .map(|fact| fact.proposition().clone())
                    .collect::<Vec<_>>()
            };
            let base_len = path_facts.len();
            let mut query = retained.clone().map(|(facts, _)| facts).unwrap_or_else(|| {
                path_facts
                    .iter()
                    .fold(driver_proof.facts().clone(), |facts, fact| {
                        facts.with_kernel_checked_fact(fact.clone())
                    })
            });
            let mut authority = driver_proof.facts().clone();
            if resumed
                && pending.iter().skip(1).all(|step| {
                    !step.reads_deferred_binding
                        && matches!(
                            step.tactic,
                            PostExecutionTactic::Have(_) | PostExecutionTactic::Apply(_)
                        )
                })
            {
                let entry = driver_proof.open_continuing_outcome(path_index)?;
                for fact in advance_return_sequence(
                    entry,
                    &pending,
                    &mut path_evidence,
                    execution.core.frontier.next_statement_index,
                )
                .map_err(OutcomeSplitFailure::Obligation)?
                {
                    authority = authority.with_kernel_checked_fact(fact.clone());
                    query = query.with_kernel_checked_fact(fact.clone());
                    path_facts.push(fact);
                }
            }
            let retained_states = path_evidence.recorded_states.clone();
            let frame = FixedStateFrame {
                at_exceptional_exit: exception.is_some(),
                ..FixedStateFrame::from_result(&pre_state, state, result, &retained_states)
            };
            let match_cases = |source: &ProofMatch,
                               query: &PureFactStore,
                               authority: &PureFactStore,
                               bindings: OutcomeBindings<'_>| {
                let mut scoped =
                    driver_proof.with_surface_local_scope(&outcome_bindings(bindings.values));
                if let Some(integers) = bindings.integers {
                    scoped = scoped.with_integer_local_scope(integers.clone());
                }
                let cases = scoped.outcome_match_cases(
                    source,
                    OutcomeMatchInput::Candidate {
                        state,
                        query,
                        authority,
                        recorded_states: &retained_states,
                    },
                )?;
                Ok(cases)
            };
            let obligation_failed = std::cell::Cell::new(false);
            let condition_failed = std::cell::RefCell::new(None);
            let first_output = paths.len();
            let mut live = Vec::new();
            let mut original = None;
            let mut partitioner = OutcomePartitioner {
                join_root: sole.as_ref().map(|_| split_root),
                nodes: &nodes,
                lower: &|condition, facts, bindings| {
                    let mut scoped =
                        driver_proof.with_surface_local_scope(&outcome_bindings(bindings.values));
                    if let Some(integers) = bindings.integers {
                        scoped = scoped.with_integer_local_scope(integers.clone());
                    }
                    let condition =
                        scoped.substitute_fixed_state_locals_in_proposition(condition)?;
                    let condition = &condition;
                    let lower = |assumptions: &PureFactContext| {
                        lower_fixed_state_proposition_with_integer_values(
                            condition,
                            assumptions,
                            context.parameter_binding(),
                            frame,
                            &scoped.state.locals().integer_values,
                            context.spec_definitions,
                        )
                    };
                    let lowered = if retained.is_some() {
                        let retained_query = facts.iter().fold(query.clone(), |query, fact| {
                            query.with_kernel_checked_fact(fact.clone())
                        });
                        lower(retained_query.assumptions())
                    } else {
                        lower(&assumptions_from_propositions(facts))
                    };
                    lowered.map_err(|message| {
                        let message = left_scope_local(condition, context.parsed_function, bindings.values)
                            .map_or(message, |local| {
                                format!(
                                    "`{local}` is a local of `{function}`, and it left scope when `{function}` returned, at `function.exit`; after the return a condition names only the parameters and `result`, so read `{local}` at an earlier point with `at(...)`",
                                    function = context.parsed_function.name(),
                                )
                            });
                        let error = driver_proof.step_error(format!(
                            "post-execution case split could not lower its condition: {message}"
                        ));
                        *condition_failed.borrow_mut() = Some(message);
                        error
                    })
                },
                match_cases: &match_cases,
                prove: &|surface, written, facts, path_evidence, bindings| {
                    let result = (|| {
                        let mut fixed = Proof::for_fixed_state(
                            context.claim_label,
                            written.map_or(context.tactic_index, |source| source.tactic_index),
                            facts.clone(),
                            OpenBranch::frontier,
                            context.parameter_binding(),
                            FixedStateFrame {
                                recorded_states: &path_evidence.recorded_states,
                                ..frame
                            },
                            frontier_premise_anchor(&execution),
                            &path_evidence.surface_propositions,
                            context.spec_definitions,
                            context.theorem_environment,
                            &execution.core.effect_facts,
                        )
                        .with_observation_environment(
                            context.function,
                            context.resource_environment,
                        )
                        .with_surface_local_scope(&outcome_bindings(bindings.values))
                        // A returned outcome's locals have left scope: only
                        // the parameters remain.
                        .with_clause_scope(ClauseScope {
                            function: context.parsed_function,
                            bindings: context.parsed_function.parameter_scope(),
                        });
                        if let Some(integers) = bindings.integers {
                            fixed = fixed.with_integer_local_scope(integers.clone());
                        }
                        let kernel =
                            fixed.lower_surface_proposition(surface, "`cases` obligation")?;
                        let (proved, common) = if let Some(source) = written {
                            let (have, interface) = source
                                .tactic
                                .have()
                                .expect("a have node retains its source have");
                            let nested = fixed.driver().open_source_have(have)?;
                            if let Some(assertions) = interface {
                                let joined = nested.check_return_interface(have, assertions)?;
                                let common = joined.added_facts()[1..].to_vec();
                                (joined, common)
                            } else {
                                let goal = nested.goal().cloned();
                                let mut failure = None;
                                let closed =
                                    crate::surface::proof::checked_drivers::solve_nested_have(
                                        nested,
                                        have,
                                        &mut failure,
                                    )?
                                    .ok_or_else(|| {
                                        crate::surface::proof::checked_drivers::source_have_error(
                                            &fixed,
                                            have,
                                            source.tactic_index,
                                            goal.as_ref(),
                                            failure,
                                            true,
                                        )
                                    })?;
                                (closed.join()?, Vec::new())
                            }
                        } else {
                            (fixed.driver().prove_cases_disjunction(surface)?, Vec::new())
                        };
                        Ok((kernel, proved.certificate(), common))
                    })();
                    if result.is_err() {
                        obligation_failed.set(true);
                    }
                    result
                },
                emit: &mut |facts, mut path_evidence, visit| {
                    if visit == OutcomeVisit::JoinRoot && facts.len() == base_len {
                        original = Some((path.clone(), path_evidence));
                        return;
                    }
                    if visit == OutcomeVisit::Continuing {
                        live.push(paths.len() - first_output);
                    }
                    let additional = facts[base_len..]
                        .iter()
                        .cloned()
                        .map(ExecutionPureFact::new)
                        .collect::<ExecutionFacts>();
                    let published =
                        crate::kernel::program_function_execution_candidate_with_additional_facts(
                            path,
                            &additional,
                        );
                    if let Some((retained, holds_effects)) = &retained {
                        let facts = facts[base_len..]
                            .iter()
                            .fold(retained.clone(), |facts, fact| {
                                facts.with_kernel_checked_fact(fact.clone())
                            });
                        path_evidence.checked_leaf_facts =
                            Some(Arc::new((published.clone(), facts, *holds_effects)));
                    }
                    if visit == OutcomeVisit::JoinRoot {
                        original = Some((published, path_evidence));
                        return;
                    }
                    paths.push(published);
                    outcome_evidence.push(path_evidence);
                },
            };
            let fork = partition_outcome_cases(
                &mut partitioner,
                Some(root),
                &authority,
                &query,
                &mut path_facts,
                path_evidence,
            )
            .map_err(|error| {
                if obligation_failed.get() {
                    OutcomeSplitFailure::Obligation(error)
                } else if let Some(message) = condition_failed.take() {
                    OutcomeSplitFailure::Condition(message)
                } else {
                    OutcomeSplitFailure::Partition(error)
                }
            })?;
            forked |= paths.len() - first_output > 1;
            continuing = continuing.or(fork.continuation);
            departures |= fork.departures;
            // Never combine different C outcomes. Every alternative here
            // was checked against the very same incoming candidate.
            if live.len() > 1
                && fork.departures.finished
                && let Some((common, mut joined)) = original
                && let Some(routes) = live
                    .iter()
                    .map(|i| {
                        let ev = &outcome_evidence[first_output + *i];
                        let mut route = Vec::new();
                        continuing_route(split, &ev.branch_decisions, &mut route)?;
                        Some(route)
                    })
                    .collect::<Option<Vec<_>>>()
            {
                let mut next = live.iter().copied().peekable();
                let mut write = first_output;
                for read in first_output..paths.len() {
                    if next.peek() == Some(&(read - first_output)) {
                        next.next();
                    } else {
                        paths.swap(write, read);
                        outcome_evidence.swap(write, read);
                        outcome_evidence[write].branch_decisions.departed = true;
                        write += 1;
                    }
                }
                paths.truncate(write);
                outcome_evidence.truncate(write);
                joined.branch_decisions.joined = joined
                    .branch_decisions
                    .joined
                    .with_inserted(split.source_index, Arc::new(routes));
                paths.push(common);
                outcome_evidence.push(joined);
                evidence_plan.push(OutcomeEvidenceFork::Rejoin {
                    fork: Box::new(fork.evidence),
                    continuing: live,
                });
            } else {
                evidence_plan.push(fork.evidence);
            }
        }
        let candidates = crate::kernel::program_function_execution_candidates_from_retained_paths(
            checked.state().clone(),
            checked.function().clone(),
            checked.arguments().to_vec(),
            paths,
        );
        execution
            .core
            .fork_outcome_evidence(&evidence_plan)
            .map_err(|message| {
                driver_proof.step_error(format!("post-execution case split: {message}"))
            })?;
        execution.core.frontier.position = FrontierPosition::FunctionExit {
            execution: candidates,
        };
        execution.presentation.outcome_evidence = outcome_evidence.into();
        execution.presentation.partitioned_post_execution_tactics =
            execution.presentation.post_execution_tactics.clone();
        let transition = driver_proof.checked_execution_transition(
            driver_proof.facts().clone(),
            false,
            execution,
            Vec::new(),
            Vec::new(),
        );
        let state = driver_proof.publish_checked_transition(transition)?;
        Ok(ArmResult {
            continuation: continuing,
            departures,
            evidence: (
                Proof {
                    site: driver_proof.site.clone(),
                    context: driver_proof.context.clone(),
                    state,
                    node: driver_proof.node.clone(),
                },
                forked,
            ),
        })
    }
}

/// The first local of `function`'s body a post-execution condition names
/// while no proof binding shadows it: a C local the function's return took
/// out of scope.
fn left_scope_local<'f>(
    condition: &SyntaxProposition,
    function: &'f crate::languages::interface::ImportedFunction,
    bindings: Option<&PersistentBinderMap<SyntaxTerm>>,
) -> Option<&'f str> {
    let mut names = BinderSet::new();
    collect_click_proposition_referenced_binders(condition, &mut names);
    let parameters = function.parameter_scope();
    function
        .body_end_scope()?
        .keys()
        .map(String::as_str)
        .filter(|name| names.contains(*name))
        .filter(|name| !parameters.is_some_and(|scope| scope.contains_key(*name)))
        .find(|name| !bindings.is_some_and(|bindings| bindings.get(*name).is_some()))
}
