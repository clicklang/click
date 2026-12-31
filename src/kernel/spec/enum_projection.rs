//! Observe a nested field of one evaluated operand. The result is an
//! ordinary, exhaustive spec match. No condition is tested by the program,
//! and a pattern binding denotes a value, never a program local.
use super::*;

pub(in crate::kernel) fn project_enum(
    state: &ExecutionState,
    projection: &EnumProjection,
    value: &ExecutionValue,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<SpecExpressionPath>> {
    use SpecAlgebraicExpressionNode::{Binding, ProgramValue};
    let Some((input, ..)) = projection.path.first() else {
        return Ok(None);
    };
    if value.program_type() != ProgramType::Parameter(TypeParameterName::of(input)) {
        return Ok(None);
    }
    let construct = |variant: &str, fields| {
        SpecExpression::ProgramExpression(ProgramExpression::EnumConstruct {
            enum_type: projection.output,
            variant: variant.into(),
            fields,
        })
    };
    use ProjectionCase::*;
    let matched = |ty: &AlgebraicType, node, arms| SpecExpression::AlgebraicMatch {
        scrutinee: Box::new(SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node,
        }),
        arms,
    };
    let arms = ProjectionCase::build_arms(
        &projection.path,
        |(ty, cases)| (ty.variants().len() == cases.len()).then_some(cases.as_ref()),
        |(ty, _), index, case| {
            let variant = &ty.variants()[index];
            crate::instrumentation::record_deterministic_work(variant.fields.len());
            let bindings = (0..variant.fields.len())
                .map(|_| GeneratedBinderId::fresh().binding_name())
                .collect::<Vec<_>>();
            let field = |index: usize| {
                bindings
                    .get(index)
                    .cloned()
                    .map(ProgramExpression::Variable)
            };
            let body = match case {
                Empty => construct(&projection.otherwise, Vec::new()),
                Pass(index) => SpecExpression::ProgramExpression(field(index)?),
                Wrap(index) => construct(&projection.wrap, vec![field(index)?]),
                Nested {
                    field,
                    node: ((child, _), arms),
                } => matched(child, Binding(bindings.get(field)?.clone()), arms),
            };
            Some(SpecAlgebraicMatchArm {
                variant: variant.name.clone(),
                binding_types: variant.fields.clone(),
                bindings,
                body,
            })
        },
    );
    let Some(arms) = arms else { return Ok(None) };
    let expression = matched(
        input,
        ProgramValue(Box::new(SpecExpression::value(value.clone()))),
        arms,
    );
    let mut paths = evaluate_spec_expression_paths_with_bindings(
        state,
        &expression,
        assumptions,
        &BTreeMap::new(),
        budget,
    )?;
    Ok(match (paths.pop(), paths.is_empty()) {
        (Some(path), true)
            if path.facts.is_empty()
                && path.value.program_type() == ProgramType::Parameter(projection.output) =>
        {
            Some(path)
        }
        _ => None,
    })
}
