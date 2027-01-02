use super::*;

pub(in crate::surface) fn lower_outcome_proposition(
    parameter_binding: ParameterBinding<'_>,
    pre_state: &ExecutionState,
    post_state: &ExecutionState,
    result: FixedStateResult<'_>,
    available_pure_facts: &(impl PropositionSource + ?Sized),
    proposition: &SyntaxProposition,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<Proposition, String> {
    let recorded_states = RecordedStates::new();
    lower_outcome_proposition_with_recorded_states(
        parameter_binding,
        pre_state,
        post_state,
        result,
        available_pure_facts,
        proposition,
        spec_definitions,
        &recorded_states,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn lower_outcome_proposition_with_recorded_states(
    parameter_binding: ParameterBinding<'_>,
    pre_state: &ExecutionState,
    post_state: &ExecutionState,
    result: FixedStateResult<'_>,
    available_pure_facts: &(impl PropositionSource + ?Sized),
    proposition: &SyntaxProposition,
    spec_definitions: SpecDefinitions<'_>,
    recorded_states: &RecordedStates,
) -> Result<Proposition, String> {
    let values = parameter_values(parameter_binding).map_err(|error| error.message)?;
    let array_refs = array_refs_for_parameters(
        parameter_binding.parameters,
        &values,
        &post_state.program_point(),
    );
    let assumptions = assumptions_from_propositions(available_pure_facts);
    crate::surface::proof::lower_fixed_state_proposition_through_kernel(
        proposition,
        &assumptions,
        ContractEnvironment::new(&values, &array_refs).with_parameters(parameter_binding),
        FixedStateFrame::from_result(pre_state, post_state, Some(result), recorded_states),
        spec_definitions,
    )
}
