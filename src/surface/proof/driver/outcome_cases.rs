//! Drives ordinary proposition obligations before deferred outcome splits.
use super::*;
use crate::surface::proof::driver::branching::{ReturnSequence, interpret_return_prefix};
use crate::surface::proof::driver::{OutcomeSplitFailure, ProofDriver};
use crate::surface::proof::proof_object::{OutcomeBindings, OutcomeMatchInput};

/// Run the operations between a checked join and its successor.
/// The expansion cursor later places these certificates at their source sites.
fn advance_return_sequence<'a>(
    entry: Proof<'a>,
    pending: &[DeferredPostExecutionTactic],
    evidence: &mut OutcomeEvidence,
) -> Result<(Proof<'a>, Vec<Proposition>), ClickError> {
    use crate::surface::proof::claim_proofs::check_return_operation;
    let (end, certificates) = interpret_return_prefix(entry.clone(), pending, |state, step| {
        if let PostExecutionTactic::Open {
            resource,
            body: None,
            ..
        } = &step.tactic
        {
            let (opened, template) = state
                .at_source_tactic(step.source_index)
                .open_outcome_resource_scope(resource)?;
            evidence.branch_decisions.opened_scopes.insert(
                step.source_index,
                ReturnScopeEvidence {
                    restoration: template,
                    closed: None,
                },
            );
            return Ok((opened, None));
        }
        let (checked, certificate) = check_return_operation(state, step, None)?;
        let retained = ReturnStepEvidence::new(&checked, certificate);
        Ok((checked, Some(retained)))
    })?;
    evidence.branch_decisions.sequence_locals = Some(Arc::new(end.state.locals().clone()));
    let delta = end
        .facts()
        .introduced_since(entry.facts())
        .ok_or_else(|| entry.step_error("shared return sequence lost its fact root"))?;
    let decisions = &mut evidence.branch_decisions;
    for (site, certificate) in certificates {
        let Some(certificate) = certificate else {
            continue;
        };
        decisions.sequence_steps = decisions.sequence_steps.with_inserted(site, certificate);
    }
    evidence.surface_propositions = end
        .focused_outcome_data()
        .ok_or_else(|| entry.step_error("shared return sequence lost its outcome"))?
        .surface_propositions
        .clone();
    Ok((end, delta))
}

/// The facts a return path can reopen from: the frontier's, and the leaf's
/// when the path kept its own.
fn shared_return_receivers<'e>(
    frontier: &'e Proof<'_>,
    evidence: &'e OutcomeEvidence,
) -> Vec<&'e PureFactContext> {
    let leaf = evidence.checked_leaf_facts.as_deref();
    std::iter::once(frontier.facts())
        .chain(leaf.map(|(_, facts, _)| facts))
        .map(|facts| facts.assumptions())
        .collect()
}

/// Attach only facts checked between the common entry and this exit.
/// The candidate and the optional cached fact root must advance together.
fn publish_return_delta(
    entry: &Proof<'_>,
    candidate: &FunctionExecutionCandidate,
    evidence: &mut OutcomeEvidence,
    proof: &Proof<'_>,
) -> Result<FunctionExecutionCandidate, ClickError> {
    let delta = proof
        .facts()
        .introduced_since(entry.facts())
        .ok_or_else(|| entry.step_error("return block lost its fact root"))?;
    evidence.surface_propositions = proof
        .focused_outcome_data()
        .ok_or_else(|| entry.step_error("return block lost its outcome"))?
        .surface_propositions
        .clone();
    if delta.is_empty() {
        return Ok(candidate.clone());
    }
    let additional = delta
        .iter()
        .cloned()
        .map(ExecutionPureFact::new)
        .collect::<ExecutionFacts>();
    let published = crate::kernel::program_function_execution_candidate_with_additional_facts(
        candidate,
        &additional,
    );
    evidence.checked_leaf_facts = evidence
        .checked_leaf_facts
        .as_deref()
        .filter(|(prior, _, _)| prior.shares_record_with(candidate))
        .map(|(_, facts, effects)| {
            let facts = delta.into_iter().fold(facts.clone(), |state, fact| {
                state.with_kernel_checked_fact(fact)
            });
            Arc::new((published.clone(), facts, *effects))
        });
    Ok(published)
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Only one checked successor can own the next written operation.
    /// A rejoin counts once, irrespective of its number of covered arms.
    pub(in crate::surface::proof) fn split_outcome_paths(
        &self,
        split: &DeferredPostExecutionTactic,
    ) -> Result<ArmResult<(), Proof<'a>>, OutcomeSplitFailure> {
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
        let mut departures_to_advance = Vec::new();
        let mut evidence_plan = Vec::with_capacity(checked.paths().len());
        let pending = execution
            .presentation
            .post_execution_tactics
            .suffix_since(&execution.presentation.partitioned_post_execution_tactics)
            .ok_or_else(|| driver_proof.step_error("deferred case proof lost its source prefix"))?;
        let incoming = checked.paths().iter().enumerate().filter_map(|(i, _)| {
            let evidence = execution.evidence_for_outcome(i);
            (!evidence.branch_decisions.departed).then_some(evidence)
        });
        let Some(sequence) = ReturnSequence::prepare(
            &pending,
            split,
            execution
                .presentation
                .partitioned_post_execution_tactics
                .is_empty(),
            incoming,
            |evidence, site| evidence.branch_decisions.checked_joins.get(&site).is_some(),
        ) else {
            return Ok(ArmResult::continuing((), driver_proof.clone()));
        };
        let ambient_delta = execution
            .presentation
            .outcome_fact_root
            .as_ref()
            .and_then(|root| driver_proof.facts().introduced_since(root));
        let mut successors = 0;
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
            let advanced;
            let mut sequence_end = None;
            let path = if let Some(steps) = sequence.shared {
                let mut entry = driver_proof.open_continuing_outcome(path_index)?;
                if let Some(scope) = &path_evidence.branch_decisions.sequence_locals {
                    entry = entry.with_kernel_state(entry.state.with_locals((**scope).clone()));
                }
                let (end, delta) = advance_return_sequence(entry, steps, &mut path_evidence)
                    .map_err(OutcomeSplitFailure::Obligation)?;
                // A resumed sequence has a single checked continuation. Split
                // that exact proof prefix, including facts from earlier joins.
                authority = end.facts().clone();
                for fact in delta {
                    query = query.with_kernel_checked_fact(fact.clone());
                    path_facts.push(fact);
                }
                let source = end
                    .execution()
                    .ok_or_else(|| end.step_error("return sequence lost its execution"))?;
                let base = execution.core.execution_evidence()[path_index].clone();
                // The split reads the query beside this state, and each arm
                // extends the retained facts.
                let mut receivers = shared_return_receivers(driver_proof, &path_evidence);
                receivers.push(query.assumptions());
                receivers.extend(retained.iter().map(|(facts, _)| facts.assumptions()));
                advanced = execution
                    .core
                    .advance_shared_return(
                        path_index,
                        &source.core,
                        path_index,
                        &base,
                        path,
                        &receivers,
                    )
                    .map_err(|message| end.step_error(message))?;
                sequence_end = Some(end);
                &advanced
            } else {
                path
            };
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
                    successors += 1;
                    evidence_plan.push(OutcomeEvidenceFork::Keep);
                    continue;
                }
            };
            let sequence_locals = path_evidence.branch_decisions.sequence_locals.clone();
            // A node's own scope, over the names the shared return sequence
            // obtained since it was written.
            let outcome_scope = |bindings: &OutcomeBindings<'_>| {
                fn over<V: Clone + PartialEq>(
                    held: &PersistentBinderMap<V>,
                    written: Option<&PersistentBinderMap<V>>,
                ) -> PersistentBinderMap<V> {
                    let mut names = held.clone();
                    for (name, _, value) in written.into_iter().flat_map(|w| held.diff(w)) {
                        if let Some(value) = value {
                            names.insert(name.clone(), value.clone());
                        }
                    }
                    names
                }
                let held = sequence_locals
                    .as_deref()
                    .unwrap_or_else(|| driver_proof.state.locals());
                let values = bindings.values.unwrap_or(&held.values);
                LexicalScope {
                    values: match &exception {
                        Some(exception) if !values.contains_key("exception") => {
                            values.with_inserted("exception", exception.clone())
                        }
                        _ => values.clone(),
                    },
                    integers: bindings.integers.cloned().unwrap_or_else(|| {
                        over(&held.integer_values, bindings.written.map(|w| &w.integers))
                    }),
                    algebraics: bindings.algebraics.cloned().unwrap_or_else(|| {
                        over(
                            &held.algebraic_values,
                            bindings.written.map(|w| &w.algebraics),
                        )
                    }),
                }
            };
            let retained_states = path_evidence.recorded_states.clone();
            let frame = FixedStateFrame {
                at_exceptional_exit: exception.is_some(),
                ..FixedStateFrame::from_result(&pre_state, state, result, &retained_states)
            };
            let match_cases = |source: &ProofMatch,
                               query: &PureFactStore,
                               authority: &PureFactStore,
                               bindings: OutcomeBindings<'_>| {
                let scoped = driver_proof.with_lexical_scope(outcome_scope(&bindings));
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
                join_root: sequence.join_root,
                joining: false,
                base: base_len,
                leaves: Vec::new(),
                pending_interfaces: Default::default(),
                coverage: Default::default(),
                prepare: &|step, facts, ev, bindings, opening| {
                    let mut entry = match &sequence_end {
                        Some(entry) => entry.clone(),
                        None => driver_proof.open_continuing_outcome(path_index)?,
                    };
                    let start = if let Some(previous) = &ev.branch_decisions.partition_binding {
                        entry = entry.with_kernel_state(previous.checked.state.clone());
                        previous.next_fact
                    } else {
                        base_len
                    };
                    entry = entry.with_lexical_scope(outcome_scope(&bindings));
                    let entry = entry.with_claim_lowering_facts(driver_proof, &facts[start..])?;
                    PreparedReturnStep::check(
                        entry.at_source_tactic(step.source_index),
                        step,
                        opening,
                    )
                },
                lower: &|condition, facts, bindings| {
                    let scoped = driver_proof.with_lexical_scope(outcome_scope(&bindings));
                    let condition =
                        scoped.substitute_fixed_state_locals_in_proposition(condition)?;
                    let condition = &condition;
                    let lower = |assumptions: &PureFactContext| {
                        lower_fixed_state_proposition_with_mathematical_locals(
                            condition,
                            assumptions,
                            context.parameter_binding(),
                            frame,
                            &scoped.state.locals().integer_values,
                            &scoped.state.locals().algebraic_values,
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
                        let fixed = Proof::for_fixed_state(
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
                        .with_lexical_scope(outcome_scope(&bindings))
                        // A returned outcome's locals have left scope: only
                        // the parameters remain.
                        .with_clause_scope(ClauseScope {
                            function: context.parsed_function,
                            bindings: context.parsed_function.parameter_scope(),
                        });
                        let kernel =
                            fixed.lower_surface_proposition(surface, "`cases` obligation")?;
                        let (proved, prepared) = if let Some(source) = written {
                            let have = source
                                .tactic
                                .have()
                                .expect("a have node retains its source have");
                            let nested = fixed.driver().open_source_have(have)?;
                            let goal = nested.goal().cloned();
                            let mut failure = None;
                            let closed = crate::surface::proof::checked_drivers::solve_nested_have(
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
                            let prepared = PreparedReturnHave::capture(&closed);
                            (closed.join()?, Some(prepared))
                        } else {
                            (fixed.driver().prove_cases_disjunction(surface)?, None)
                        };
                        Ok((kernel, proved.certificate(), prepared))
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
                    if matches!(visit, OutcomeVisit::Continuing | OutcomeVisit::Interface(_)) {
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
            path_evidence.branch_decisions.return_sites = Default::default();
            let mut cursor = outcome_cursor(std::slice::from_ref(split), None);
            sequence.enter(&mut cursor);
            let fork = partition_outcome_cases(
                &mut partitioner,
                cursor,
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
            let mut coverage = partitioner.coverage;
            let split_path = paths.len() - first_output > 1;
            departures |= fork.departures;
            // Never combine different C outcomes. Every alternative here
            // was checked against the very same incoming candidate.
            if (split_path || !coverage.nested.is_empty() || coverage.finishes_interface)
                && let Some((common, mut joined)) = original
            {
                let mut survivors = live.iter().copied().peekable();
                let routes = outcome_evidence[first_output..]
                    .iter()
                    .enumerate()
                    .map(|(i, ev)| {
                        let continues = survivors.next_if_eq(&i).is_some();
                        for edge in ev.branch_decisions.return_sites.iter() {
                            if let ReturnEdge::Arm(site, _) = edge
                                && let Some(proved) = ev.case_obligations.get(site)
                            {
                                coverage
                                    .disjunctions
                                    .entry(*site)
                                    .or_insert_with(|| proved.clone());
                            }
                        }
                        (
                            continues,
                            ev.branch_decisions.return_sites.iter().copied().collect(),
                        )
                    })
                    .collect::<Vec<_>>();
                // A single survivor retains its entire path, including guards
                // with no independent surface spelling.
                let common = match live.as_slice() {
                    [only] => paths[first_output + *only].clone(),
                    _ => common,
                };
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
                let entry = match sequence_end {
                    Some(entry) => entry,
                    None => driver_proof.open_continuing_outcome(path_index)?,
                };
                let mut checks = crate::surface::proof::claim_proofs::ReturnChecks::default();
                let checked = crate::surface::proof::claim_proofs::check_joined_return(
                    &entry.at_source_tactic(split.source_index),
                    split,
                    &routes,
                    &coverage,
                    &mut checks,
                )
                .map_err(OutcomeSplitFailure::Obligation)?;
                execution
                    .core
                    .retain_joined_return_tactics(path_index, checks.applied_tactics);
                for i in first_output..write {
                    let evidence = &mut outcome_evidence[i];
                    evidence.branch_decisions.resolved = checks.resolved.clone();
                    let Some(prefix) = evidence
                        .branch_decisions
                        .return_sites
                        .iter()
                        .filter_map(|edge| checks.prefixes.get(edge))
                        .next_back()
                    else {
                        continue;
                    };
                    let Some(before) = &prefix.end else { continue };
                    for (site, selector) in prefix.joins.iter() {
                        evidence
                            .branch_decisions
                            .checked_joins
                            .insert(*site, selector.clone());
                    }
                    for (site, template) in prefix.opened.iter() {
                        evidence
                            .branch_decisions
                            .opened_scopes
                            .insert(*site, template.clone());
                    }
                    if !prefix.steps.is_empty()
                        || !prefix.opened.is_empty()
                        || !prefix.joins.is_empty()
                    {
                        departures_to_advance.push((
                            i,
                            path_index,
                            execution.core.execution_evidence()[path_index].clone(),
                            before.clone(),
                        ));
                        paths[i] = publish_return_delta(&entry, &paths[i], evidence, before)?;
                        for (site, step) in prefix.steps.iter() {
                            evidence
                                .branch_decisions
                                .sequence_steps
                                .insert(*site, step.clone());
                        }
                    }
                }
                let Some(group) = checked.evidence else {
                    evidence_plan.push(fork.evidence);
                    continue;
                };
                departures |= checked.departures;
                successors += usize::from(checked.continuation.is_some());
                joined.branch_decisions.departed = checked.continuation.is_none();
                joined
                    .branch_decisions
                    .checked_joins
                    .insert(split.source_index, group.join);
                paths.push(publish_return_delta(
                    &entry,
                    &common,
                    &mut joined,
                    &group.end,
                )?);
                outcome_evidence.push(joined);
                evidence_plan.push(if split_path {
                    OutcomeEvidenceFork::Rejoin {
                        fork: Box::new(fork.evidence),
                        continuing: live,
                    }
                } else {
                    fork.evidence
                });
            } else {
                successors += live.len();
                evidence_plan.push(fork.evidence);
            }
        }
        if successors > 1
            && let PostExecutionTactic::If {
                ensuring: Some(_),
                disjunction,
                ..
            } = &split.tactic
        {
            let name = if *disjunction { "cases" } else { "if" };
            return Err(OutcomeSplitFailure::Obligation(
                driver_proof.at_source_tactic(split.source_index)
                    .step_error(format!("the arms of this proof `{name}` after execution do not rejoin at the requested `ensuring` interface"))
                    .with_failed_tactic(name)
                    .with_proof_refusal(ProofRefusal::Tactic)
            ));
        }
        execution
            .core
            .fork_outcome_evidence(&evidence_plan)
            .map_err(|message| {
                driver_proof.step_error(format!("post-execution case split: {message}"))
            })?;
        for (i, parent, base, before) in departures_to_advance {
            let source = before
                .execution()
                .ok_or_else(|| before.step_error("private exit lost its execution"))?;
            paths[i] = execution
                .core
                .advance_shared_return(
                    i,
                    &source.core,
                    parent,
                    &base,
                    &paths[i],
                    &shared_return_receivers(driver_proof, &outcome_evidence[i]),
                )
                .map_err(|message| before.step_error(message))?;
        }
        let candidates = crate::kernel::program_function_execution_candidates_from_retained_paths(
            checked.state().clone(),
            checked.function().clone(),
            checked.arguments().to_vec(),
            paths,
        );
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
            continuation: (successors == 1).then_some(()),
            departures,
            evidence: Proof {
                site: driver_proof.site.clone(),
                context: driver_proof.context.clone(),
                state,
                node: driver_proof.node.clone(),
            },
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
