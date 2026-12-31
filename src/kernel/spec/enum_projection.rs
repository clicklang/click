//! Observe a nested field of one evaluated operand. The result is an
//! ordinary, exhaustive spec match. No condition is tested by the program,
//! and a pattern binding denotes a value, never a program local.
use super::*;

struct Resolved<'a> {
    nodes: Vec<(AlgebraicType, &'a ProjectionNode)>,
    result: ProgramType,
}

impl EnumProjection {
    /// Resolve a path against the actual instantiation. A field's type
    /// comes from the declaration even when its arm is inactive. The
    /// same declaration check as ordinary matches enforces coverage.
    fn resolve(&self, input: &AlgebraicType) -> Option<Resolved<'_>> {
        use ProjectionCase::*;
        let mut nodes = vec![(input.clone(), self.path.first()?)];
        let mut result = match self.output {
            ProjectionOutput::Field => None,
            ProjectionOutput::Repack { ty, .. } => Some(ProgramType::Parameter(ty)),
        };
        for (id, branch) in self.path.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1 + branch.cases.len());
            let ty = nodes.get(id)?.0.clone();
            if branch.datatype != ty.name() || branch.variants.len() != branch.cases.len() {
                return None;
            }
            let variants = ty.match_variants(
                &branch.variants,
                |(name, _)| name,
                |(_, arity), variant| variant.fields.len() == *arity,
            )?;
            for ((_, declaration), case) in variants.into_iter().zip(branch.cases.iter()) {
                match *case {
                    Nested { field, node } => {
                        if node != nodes.len() {
                            return None;
                        }
                        let nested = ty.resolve_nested_type(declaration.fields.get(field)?)?;
                        nodes.push((nested, self.path.get(node)?));
                    }
                    Pass(field) if matches!(self.output, ProjectionOutput::Field) => {
                        let (AlgebraicValueType::Program(field_type)
                        | AlgebraicValueType::ObjectPointer(field_type, _)) =
                            *declaration.fields.get(field)?
                        else {
                            return None;
                        };
                        if result
                            .replace(field_type)
                            .is_some_and(|old| old != field_type)
                        {
                            return None;
                        }
                    }
                    Empty | Wrap(_) if matches!(self.output, ProjectionOutput::Field) => {
                        return None;
                    }
                    _ => {}
                }
            }
        }
        Some(Resolved {
            nodes,
            result: result?,
        })
    }

    pub fn projected_type(&self, input: &AlgebraicType) -> Option<ProgramType> {
        Some(self.resolve(input)?.result)
    }

    pub fn result_type(&self, input: ProgramType) -> Option<ProgramType> {
        let ProgramType::Parameter(name) = input else {
            return None;
        };
        self.projected_type(&name.algebraic_type())
    }
}

pub(in crate::kernel) fn project_enum(
    state: &ExecutionState,
    projection: &EnumProjection,
    value: &ExecutionValue,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<SpecExpressionPath>> {
    use SpecAlgebraicExpressionNode::{Binding, ProgramValue};
    let ProgramType::Parameter(name) = value.program_type() else {
        return Ok(None);
    };
    let Some(resolved) = projection.resolve(&name.algebraic_type()) else {
        return Ok(None);
    };
    let construct = |fields: Vec<ProgramExpression>| {
        let (&enum_type, variant) = projection.output.constructor(!fields.is_empty())?;
        Some(SpecExpression::ProgramExpression(
            ProgramExpression::EnumConstruct {
                enum_type,
                variant: variant.into(),
                fields,
            },
        ))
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
        &resolved.nodes,
        |(_, branch)| Some(branch.cases.as_ref()),
        |(ty, branch), index, case| {
            let variant = ty.variant(&branch.variants[index].0)?;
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
                Empty => construct(Vec::new())?,
                Pass(index) => SpecExpression::ProgramExpression(field(index)?),
                Wrap(index) => construct(vec![field(index)?])?,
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
        &resolved.nodes[0].0,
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
            if path.facts.is_empty() && path.value.program_type() == resolved.result =>
        {
            Some(path)
        }
        _ => None,
    })
}
