use super::*;

pub(in crate::surface::proof) struct CheckedStatementStep {
    pub(in crate::surface::proof) execution: ExecutionProofState,
    pub(in crate::surface::proof) facts: PureFactStore,
    pub(in crate::surface::proof) added_facts: Vec<Proposition>,
}

/// Checks one statement transition in the complete proof context with the
/// caller-selected prerequisite policy, and atomically advances the
/// caller-selected execution successor.
pub(in crate::surface::proof) fn check_statement_step_with_policy(
    execution: &mut ExecutionProofState,
    proof_context: &ExecutionProofContext<'_>,
    requirement_pure_facts: &PureFactStore,
    prerequisite_policy: StatementPrerequisitePolicy,
) -> Result<CheckedStatementStep, ClickError> {
    let function_block = proof_context.function_block;
    let function = proof_context.function;
    let parsed_function = proof_context.parsed_function;
    let arguments = proof_context.arguments;
    let predicate_environment = proof_context.spec_definitions.predicates;
    let click_function_environment = proof_context.spec_definitions.functions;
    let claim_label = proof_context.claim_label;
    let tactic_index = proof_context.tactic_index;

    // The proof's premises and observable resources are those it had before
    // this statement. The checked entry supplies the bound C state for the
    // statement itself and for its entry program point.
    let incoming_state = execution.core.state.clone();
    let state = &*incoming_state;
    execution.core.materialize_original_entry();
    let assumptions = requirement_pure_facts.assumptions();
    // A bare `step()` executes in the whole proof context: prerequisites
    // are proved from it, and nothing is transported per step because the
    // kernel keeps cell names it can prove unwritten from that context.
    let tactic_name = proof_context.step_tactic_name;
    let loop_step_policy = LoopStepPolicy::EnterBody;
    // Resuming from a completed branch region reaches this statement without
    // recording its entry state. Later facts may still name this boundary.
    record_current_statement_entry(
        &execution.core.frontier,
        &mut execution.presentation.recorded_states,
        &execution.core.state,
        function_block,
        function,
        arguments,
        claim_label,
        tactic_index,
        tactic_name,
    )?;
    let pre_state = proof_context
        .old_reference_state(&execution.core.frontier, state)
        .clone();
    let mut step_facts = Vec::new();
    // Membership of the list as it grows, without scanning it per entry.
    let mut listed = std::collections::HashSet::new();
    // Cases listed by an earlier statement on this path are already in its
    // facts and presentation; list only those opened since.
    let opened_cases = execution
        .presentation
        .case_assumptions
        .suffix_after_shared(&execution.presentation.listed_case_assumptions);
    for case in &opened_cases {
        if case.is_match_continuation() {
            continue;
        }
        let branch_fact = if let Some(fact) = &case.fact {
            fact.clone()
        } else {
            let proposition = lower_fixed_state_proposition_with_assumptions(
                &case.condition,
                assumptions,
                ParameterBinding::new(parsed_function.parameters(), arguments),
                FixedStateFrame::new(&pre_state, state, None, &execution.presentation.recorded_states),
                SpecDefinitions::new(predicate_environment, click_function_environment),
            )
            .map_err(|message| {
                ClickError::new(format!(
                    "`{claim_label}` tactic {tactic_index}: could not lower enclosing proof-branch condition: {message}"
                ))
            })?;
            if case.value {
                proposition
            } else {
                match proposition {
                    Proposition::ConditionIs(condition, value) => {
                        Proposition::condition_is(condition, !value)
                    }
                    Proposition::Not(body) => *body,
                    proposition => Proposition::Not(Box::new(proposition)),
                }
            }
        };
        if requirement_pure_facts
            .available_across_effects(&branch_fact, &execution.core.effect_facts)
            && listed.insert(branch_fact.clone())
        {
            step_facts.push(branch_fact);
        }
    }
    for resource_fact in state
        .resources()
        .observable_facts_assuming_valid(assumptions)
    {
        if listed.insert(resource_fact.clone()) {
            step_facts.push(resource_fact);
        }
    }
    let step_facts = PureFactList::for_statement(step_facts, requirement_pure_facts);
    let previous_effect_count = execution.core.effect_facts.len();
    let successor = execute_step_successor_from_frontier_position(
        execution,
        proof_context,
        &step_facts,
        tactic_name,
        prerequisite_policy,
        loop_step_policy,
        Some(assumptions),
    )?;
    let mut completed = successor.execution;
    completed.presentation.listed_case_assumptions =
        completed.presentation.case_assumptions.clone();
    let mut facts = requirement_pure_facts.publish_statement_view(
        successor.pure_facts.into_store(),
        &completed.core.publication_case_prefix(),
    );
    // The checked core appends the selected statement's certified evidence.
    // Publish its typed read metadata as well as its proposition; walk only
    // this step's suffix, rather than earlier effects or ambient proof facts.
    let effect_delta = completed
        .core
        .effect_facts
        .len()
        .saturating_sub(previous_effect_count);
    for fact in completed.core.effect_facts.iter().rev().take(effect_delta) {
        facts.retain_checked_read_fact(fact);
    }
    // A statement with several outcomes cannot attach one branch's facts to
    // every candidate. Loop-return producers also keep their own premises.
    completed.presentation.checked_leaf_facts = completed
        .core
        .frontier
        .execution()
        .filter(|paths| paths.path_count() == 1)
        .filter(|_| completed.core.frontier_loop_rules.is_empty())
        .map(|paths| {
            let candidate = paths.candidate_at(0).expect("one checked outcome");
            let indexed =
                completed
                    .core
                    .checked_outcome_facts(candidate, requirement_pure_facts, &facts);
            let holds_effects = indexed.is_some();
            Arc::new((
                candidate.clone(),
                indexed.unwrap_or_else(|| facts.clone()),
                holds_effects,
            ))
        });
    Ok(CheckedStatementStep {
        execution: completed,
        facts,
        added_facts: successor.introduced_facts,
    })
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/proof/checked_drivers/statement_step_tests.rs");
}
