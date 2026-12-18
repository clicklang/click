//! Quantified truth and refutation select different evidence.
//!
//! Refuting an existential checks every candidate; refuting a universal
//! selects one defined counterexample. Select the binder before lowering its
//! body, so undefinedness cannot become evidence for a refutation.

use super::*;

struct Binder {
    universal: bool,
    data: SpecUniversalBinder,
}

fn binder(proposition: &SpecProposition) -> Option<(Binder, &SpecProposition)> {
    use SpecProposition::*;
    let (universal, name, variable, sort, body) = match proposition {
        ForAllInteger {
            name,
            variable,
            body,
        }
        | ExistsInteger {
            name,
            variable,
            body,
        } => (
            matches!(proposition, ForAllInteger { .. }),
            name,
            *variable,
            Sort::Integer,
            body,
        ),
        ForAllAlgebraic {
            name,
            variable,
            algebraic_type,
            body,
        }
        | ExistsAlgebraic {
            name,
            variable,
            algebraic_type,
            body,
        } => (
            matches!(proposition, ForAllAlgebraic { .. }),
            name,
            *variable,
            Sort::Algebraic(algebraic_type.clone()),
            body,
        ),
        ForAllInt32 {
            name,
            variable,
            body,
            ..
        }
        | ExistsInt32 {
            name,
            variable,
            body,
        } => (
            matches!(proposition, ForAllInt32 { .. }),
            name,
            *variable,
            Sort::ProgramInt32,
            body,
        ),
        ForAllMachineInteger {
            name,
            variable,
            integer_type,
            body,
            ..
        }
        | ExistsMachineInteger {
            name,
            variable,
            integer_type,
            body,
        } => (
            matches!(proposition, ForAllMachineInteger { .. }),
            name,
            *variable,
            Sort::machine_integer(*integer_type),
            body,
        ),
        ForAllPointer {
            name,
            variable,
            program_type,
            body,
        }
        | ExistsPointer {
            name,
            variable,
            program_type,
            body,
        } => (
            matches!(proposition, ForAllPointer { .. }),
            name,
            *variable,
            Sort::ProgramPointer(*program_type),
            body,
        ),
        _ => return None,
    };
    Some((
        Binder {
            universal,
            data: SpecUniversalBinder {
                name: name.clone(),
                variable,
                pointer: matches!(&sort, Sort::ProgramPointer(_)),
                integer: matches!(&sort, Sort::Integer),
                range: matches!(
                    proposition,
                    ForAllInt32 {
                        written_range: true,
                        ..
                    } | ForAllMachineInteger {
                        written_range: true,
                        ..
                    }
                ),
                sort,
            },
        },
        body,
    ))
}

/// Collect the entire prefix iteratively. Bound occurrences already name
/// their Variable. Installing binder spellings as locals would capture a
/// same-named C argument substituted under the binder (see
/// `mdtests/an_unfolded_quantifier_does_not_capture_a_same_named_argument.md`).
pub(super) fn lower_prefix(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<Vec<SpecPropositionPath>>> {
    let mut body = proposition;
    let mut negative = false;
    let mut binders = Vec::new();
    loop {
        if let SpecProposition::Not(inner) = body {
            negative = !negative;
            body = inner;
            continue;
        }
        let Some((mut binder, inner)) = binder(body) else {
            break;
        };
        binder.universal ^= negative;
        binders.push(binder);
        body = inner;
    }
    if binders.is_empty() {
        return Ok(None);
    }
    // Machine binders carry their range in their format, so the body
    // uses the incoming assumptions unchanged.
    let mut paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        body,
        assumptions,
        budget,
    )?;
    if negative {
        paths = paths.into_iter().map(wrap_spec_negation_path).collect();
    }
    for binder in binders.into_iter().rev() {
        paths = binder.wrap(
            paths,
            &[
                Some(assumptions),
                budget.budget.binder_obligation_facts.as_ref(),
            ],
        )?;
    }
    Ok(Some(paths))
}

/// The simple implication route lowers just the outer binder before
/// processing the body's prefix. Only its machine universals discharge
/// requirements against the incoming context at this step.
pub(super) fn lower_single(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let (binder, body) = binder(proposition).expect("quantified proposition");
    let paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        body,
        assumptions,
        budget,
    )?;
    let known = [
        Some(assumptions),
        budget.budget.binder_obligation_facts.as_ref(),
    ];
    let machine_universal = matches!(
        proposition,
        SpecProposition::ForAllMachineInteger { .. } | SpecProposition::ForAllInt32 { .. }
    );
    binder.wrap(paths, if machine_universal { &known } else { &[] })
}

impl Binder {
    fn wrap(
        self,
        paths: Vec<SpecPropositionPath>,
        known: &[Option<&PureFactContext>],
    ) -> ExecutionResult<Vec<SpecPropositionPath>> {
        let data = self.data;
        if self.universal {
            paths
                .into_iter()
                .map(|path| wrap_spec_universal_path(path, &data, known))
                .collect()
        } else {
            Ok(vec![
                existential::ScopedExistential::new(data.name, data.variable, data.sort, paths)
                    .into_checked_path()?,
            ])
        }
    }
}
