use super::*;

pub(in crate::surface) fn evaluate_contract_expression_with_environment(
    parameter_values: &ProgramValueBindings,
    array_refs: &ClickArrayRefs,
    pre_state: &ExecutionState,
    post_state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
    assumptions: &PureFactContext,
    expression: &SyntaxTerm,
    spec_definitions: SpecDefinitions<'_>,
    recorded_states: &RecordedStates,
    opaque_click_functions: &mut BTreeSet<String>,
) -> Result<crate::kernel::ExecutionValue, String> {
    crate::surface::proof::evaluate_fixed_state_program_value(
        expression,
        assumptions,
        ContractEnvironment::new(parameter_values, array_refs),
        Default::default(),
        FixedStateFrame::from_result(pre_state, post_state, result, recorded_states),
        spec_definitions,
        opaque_click_functions,
    )
}
