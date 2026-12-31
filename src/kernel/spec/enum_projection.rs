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
    let mut node = ProgramValue(Box::new(SpecExpression::value(value.clone())));
    let mut pending = Vec::new();
    for (ty, selected, index) in &projection.path {
        crate::instrumentation::record_deterministic_work(1);
        let mut arms = Vec::with_capacity(ty.variants().len());
        for variant in ty.variants() {
            crate::instrumentation::record_deterministic_work(1 + variant.fields.len());
            arms.push(SpecAlgebraicMatchArm {
                variant: variant.name.clone(),
                binding_types: variant.fields.clone(),
                bindings: (0..variant.fields.len())
                    .map(|_| GeneratedBinderId::fresh().binding_name())
                    .collect(),
                body: construct(&projection.otherwise, Vec::new()),
            });
        }
        let Some(binding) = arms.get(*selected).and_then(|arm| arm.bindings.get(*index)) else {
            return Ok(None);
        };
        let scrutinee = Box::new(SpecAlgebraicExpression {
            algebraic_type: ty.clone(),
            node,
        });
        node = Binding(binding.clone());
        pending.push((scrutinee, arms, *selected));
    }
    let Binding(field) = node else {
        return Ok(None);
    };
    let field = ProgramExpression::Variable(field);
    let mut expression = match &projection.wrap {
        None => SpecExpression::ProgramExpression(field),
        Some(variant) => construct(variant, vec![field]),
    };
    for (scrutinee, mut arms, selected) in pending.into_iter().rev() {
        arms[selected].body = expression;
        expression = SpecExpression::AlgebraicMatch { scrutinee, arms };
    }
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
