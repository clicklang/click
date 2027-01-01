//! The part of a match that names a place. Each arm selects a field
//! of its own pattern or matches that field again. Types come from the
//! declaration of the operand, independently of the active constructor.

use super::*;
use crate::kernel::{
    AlgebraicType, EnumProjection, ProjectionCase, ProjectionNode, ProjectionOutput,
};
use std::sync::Arc;

pub(super) enum Projection<'a> {
    Field { variant: &'a str, index: usize },
    Match(EnumProjection),
}

impl<'a> Projection<'a> {
    pub(super) fn of(arms: &'a [AlgebraicMatchArm]) -> Option<Self> {
        // Keep the direct field read used by program tuple accesses.
        if let Some(index) = tuples::projected_index(arms) {
            return Some(Self::Field {
                variant: &arms[0].variant,
                index,
            });
        }
        let mut pending = vec![arms];
        let mut path = Vec::new();
        while let Some(&arms) = pending.get(path.len()) {
            let datatype = &arms.first()?.type_name;
            let mut variants = Vec::with_capacity(arms.len());
            let mut cases = Vec::with_capacity(arms.len());
            for arm in arms {
                crate::instrumentation::record_deterministic_work(1 + arm.bindings.len());
                if &arm.type_name != datatype {
                    return None;
                }
                variants.push((arm.variant.clone(), arm.bindings.len()));
                cases.push(match &arm.body {
                    SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                        let field = bound_field(&arm.bindings, scrutinee)?;
                        let node = pending.len();
                        pending.push(arms);
                        ProjectionCase::Nested { field, node }
                    }
                    body => ProjectionCase::Pass(bound_field(&arm.bindings, body)?),
                });
            }
            path.push(ProjectionNode {
                datatype: datatype.clone(),
                variants: variants.into(),
                cases: cases.into(),
            });
        }
        Some(Self::Match(EnumProjection {
            path: path.into(),
            output: ProjectionOutput::Field,
        }))
    }

    pub(super) fn result_type(&self, input: &AlgebraicType) -> Option<ProgramType> {
        match self {
            Self::Field { variant, index } => input.program_field_type(variant, *index),
            Self::Match(projection) => projection.projected_type(input),
        }
    }

    pub(super) fn apply(self, value: ProgramExpression) -> ProgramExpression {
        let value = Box::new(value);
        match self {
            Self::Field { variant, index } => ProgramExpression::EnumField {
                value,
                variant: variant.into(),
                index,
            },
            Self::Match(projection) => ProgramExpression::EnumProject {
                value,
                projection: Arc::new(projection),
            },
        }
    }
}

/// The position of a field reference in this arm's lexical scope. Use
/// binder identities for generated patterns, including nested matches.
pub(super) fn bound_field(bindings: &[SurfaceBinder], value: &SyntaxTerm) -> Option<usize> {
    // The last binding of a name is the one the body sees.
    if let Some(id) = value.generated_binder() {
        return bindings
            .iter()
            .rposition(|binding| *binding == SurfaceBinder::Generated(id));
    }
    let body = match value {
        // `program::x` always denotes the outer program binding.
        SyntaxTerm::Binding(name) => name.as_str(),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => name.as_str(),
        SyntaxTerm::AlgebraicVariable {
            name: SurfaceBinder::Written(name),
            ..
        } => name.as_str(),
        _ => return None,
    };
    bindings
        .iter()
        .rposition(|binding| binding.written() == Some(body))
}

/// A projection only selects part of a saved result. Its pointer still
/// denotes the recorded value, with the stride of its declared field.
pub(super) fn recorded_result(mut term: &SyntaxTerm) -> bool {
    while let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = term
        && Projection::of(arms).is_some()
    {
        term = scrutinee;
    }
    matches!(term, SyntaxTerm::RegionResult(_))
}

#[cfg(test)]
#[test]
fn a_field_selection_uses_the_arms_own_declaration() {
    let names = [SurfaceBinder::Written("p".into()), SurfaceBinder::fresh()];
    assert_eq!(bound_field(&names, &names[0].reference()), Some(0));
    assert_eq!(bound_field(&names, &names[1].reference()), Some(1));
    assert_eq!(
        bound_field(&names, &SyntaxTerm::ProgramBinding("p".into())),
        None
    );
    assert_eq!(
        bound_field(&names, &SurfaceBinder::fresh().reference()),
        None
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/projections.rs");
}
