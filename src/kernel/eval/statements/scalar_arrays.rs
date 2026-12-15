//! Scalar-array initialization and region writes. Storage and retained derivations
//! are compact; authority, source initialization, and coercion remain checked.
use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn execute(
    state: &ExecutionState,
    target: &ProgramExpression,
    source: &ProgramExpression,
    element_type: ProgramType,
    count: u32,
    copy: bool,
    fresh: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let mut paths = Vec::new();
    if !element_type.supports_scalar_array_write(copy) {
        return Ok(vec![path(
            StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
            vec![].into(),
            vec![],
        )]);
    }
    let Some(bytes) = count
        .checked_mul(element_type.byte_width())
        .filter(|n| *n <= i32::MAX as u32)
    else {
        return Ok(vec![path(
            StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
            vec![].into(),
            vec![],
        )]);
    };
    let copy_source = std::cell::OnceCell::new();
    for target in evaluate_expression_value_paths(state, target, assumptions, budget)? {
        let target_pointer = match &target.outcome {
            ExpressionOutcome::Value(value) => value.pointer(),
            _ => None,
        };
        let Some(target_pointer) = target_pointer else {
            paths.push(path(
                expression_error(target.outcome),
                target.facts,
                target.obligations,
            ));
            continue;
        };
        let selected =
            assumptions_with_path_context(assumptions, &target.facts, &target.obligations);
        for source in evaluate_expression_value_paths(state, source, &selected, budget)? {
            let Some((facts, mut obligations)) = merge_execution_pure_facts_and_obligations(
                &target.facts,
                &target.obligations,
                &source.facts,
                &source.obligations,
                assumptions,
            ) else {
                continue;
            };
            let value = match source.outcome {
                ExpressionOutcome::Value(value) => value,
                outcome => {
                    paths.push(path(expression_error(outcome), facts, obligations));
                    continue;
                }
            };
            let selected = assumptions_with_path_context(assumptions, &facts, &obligations);
            let value = if copy {
                Some(value)
            } else {
                crate::kernel::eval::coerce_program_value_to_type(
                    value.into_native(),
                    element_type,
                    &mut obligations,
                    &selected,
                )
                .map(ExecutionValue::Native)
            };
            let Some(value) = value else {
                paths.push(path(
                    StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    facts,
                    obligations,
                ));
                continue;
            };
            let target = target_pointer.address();
            if bytes != 0
                && let Some(refusal) = subobject_access_refusal(
                    target,
                    target_pointer,
                    bytes,
                    &facts,
                    &obligations,
                    &selected,
                )
            {
                paths.push(path(
                    StatementOutcome::UndefinedBehavior(refusal),
                    facts,
                    obligations,
                ));
                continue;
            }
            if bytes != 0 && state.memory().is_read_only_block(&target.base) {
                paths.push(path(
                    StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
                    facts,
                    obligations,
                ));
                continue;
            }
            let required = ResourceFact::own_memory(MemoryRange::from_bound_operands(
                target.clone(),
                0u32.into(),
                count.into(),
                element_type.byte_width(),
                crate::kernel::RangeIndexKind::Int32,
            ));
            if bytes != 0
                && !state.resources().owns_designated_storage_access(
                    target,
                    target_pointer.access_provenance(),
                    bytes,
                    &selected,
                )
            {
                paths.push(path(
                    StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                        resource: Box::new(required),
                    }),
                    facts,
                    obligations,
                ));
                continue;
            }
            let write_refusal = if bytes == 0 {
                None
            } else if fresh && target.base.is_local_block() {
                memory_write_storage_outcome(state, target, bytes, &selected).or_else(|| {
                    state
                        .automatic_storage_borrow_refusal(&target.base)
                        .map(StatementOutcome::RuntimeError)
                })
            } else {
                let destination = MemoryRange::from_pointer_value(
                    target_pointer,
                    crate::kernel::MachineOperandView::Shared(
                        &crate::kernel::KernelTerm::int32_literal(0),
                    ),
                    crate::kernel::MachineOperandView::Shared(
                        &crate::kernel::KernelTerm::int32_literal(count),
                    ),
                    element_type.byte_width(),
                );
                memory_region_write_obligation_outcome(
                    state,
                    target,
                    bytes,
                    &destination,
                    &selected,
                    &mut obligations,
                )
            };
            if let Some(outcome) = write_refusal {
                paths.push(path(outcome, facts, obligations));
                continue;
            }
            if copy && bytes != 0 {
                let Some(source) = value.pointer() else {
                    paths.push(path(
                        StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts,
                        obligations,
                    ));
                    continue;
                };
                if let Some(refusal) = subobject_access_refusal(
                    source.address(),
                    source,
                    bytes,
                    &facts,
                    &obligations,
                    &selected,
                ) {
                    paths.push(path(
                        StatementOutcome::UndefinedBehavior(refusal),
                        facts,
                        obligations,
                    ));
                    continue;
                }
                if !crate::kernel::api::with_extended_dag_bridging(|| {
                    state.resources().permits_designated_storage_read(
                        source.address(),
                        Some(source.access_provenance()),
                        bytes,
                        &selected,
                    )
                }) {
                    let resource = ResourceFact::view_memory(MemoryRange::from_bound_operands(
                        source.address().clone(),
                        0u32.into(),
                        count.into(),
                        element_type.byte_width(),
                        crate::kernel::RangeIndexKind::Int32,
                    ));
                    paths.push(path(
                        StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(resource),
                        }),
                        facts,
                        obligations,
                    ));
                    continue;
                }
            }
            let source_point =
                (copy && bytes != 0).then(|| copy_source.get_or_init(|| state.program_point()));
            let fresh_assumptions = fresh.then(PureFactContext::new);
            let value = if copy && let Some(source) = value.pointer() {
                ProgramValue::Pointer(source.clone())
            } else {
                value.into_native()
            };
            let memory = state.memory().clone().write_scalar_array_region_at(
                target,
                element_type,
                count,
                value,
                copy,
                fresh,
                fresh_assumptions.as_ref().unwrap_or(&selected),
                // The statement's copy reads its source where it runs.
                source_point,
            );
            let outcome = match memory {
                Ok(memory) => {
                    let mut next = state.clone();
                    next.set_memory(memory);
                    if bytes != 0
                        && let ExpressionOutcome::Value(value) = next.memory().load(target)
                    {
                        refresh_scalar_local_after_memory_store(
                            &mut next,
                            target,
                            value.byte_width(),
                            &selected,
                        );
                    }
                    StatementOutcome::Normal(Box::new(next))
                }
                Err(error) => StatementOutcome::RuntimeError(error),
            };
            paths.push(path(outcome, facts, obligations));
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn path(
    outcome: StatementOutcome,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> StatementExecutionPath {
    StatementExecutionPath::new(outcome, facts, obligations)
}
fn expression_error<T>(outcome: ExpressionOutcome<T>) -> StatementOutcome {
    match outcome {
        ExpressionOutcome::UndefinedBehavior(error) => StatementOutcome::UndefinedBehavior(error),
        ExpressionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
        ExpressionOutcome::Value(_) => StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
    }
}

#[cfg(test)]
#[test]
fn scalar_array_checks_pointer_operands_without_exporting_match_arms() {
    use crate::kernel::{
        KernelMatch, KernelMatchArm, KernelTerm, KernelTermExport, KernelTermImport, KernelType,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let ty = KernelType::Program(ProgramType::Int32);
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let matched = KernelMatch::new(
        ty.clone(),
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: crate::kernel::BindingNames::default(),
            },
            KernelTerm::variable(ty, crate::kernel::Variable(996_031)),
        )],
    )
    .unwrap()
    .into_term();
    let matched = ProgramExpression::value(ExecutionValue::Shared(matched));
    let before = (
        KernelTermExport::machine_export_count(),
        KernelMatch::scalar_output_count(),
    );
    let paths = execute(
        &ExecutionState::new(),
        &matched,
        &crate::kernel::program_expression::int32_literal(0),
        ProgramType::Int32,
        2,
        false,
        true,
        &PureFactContext::new(),
        &mut ExecutionBudget::for_new_execution(),
    )
    .unwrap();
    assert!(matches!(
        paths.as_slice(),
        [StatementExecutionPath {
            outcome: StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
            ..
        }]
    ));

    let base = Address::new(
        "local:retained_array_target".into(),
        AddressOffset::constant(0),
    );
    let target = ProgramExpression::value(ProgramValue::typed_pointer(
        base.clone(),
        ProgramType::Int32Pointer,
    ));
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(base.base.clone(), 8u32));
    let with_authority =
        state
            .clone()
            .with_resource_context(ResourceContext::new().unchecked_with_fact(
                ResourceFact::own_memory(MemoryRange::new(
                    base,
                    crate::kernel::MachineOperandView::Old(&0u32.into()),
                    crate::kernel::MachineOperandView::Old(&2u32.into()),
                )),
            ));
    for (state, has_authority) in [(state, false), (with_authority, true)] {
        let paths = execute(
            &state,
            &target,
            &matched,
            ProgramType::Int32,
            2,
            true,
            true,
            &PureFactContext::new(),
            &mut ExecutionBudget::for_new_execution(),
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one refused copy path");
        };
        assert!(matches!(
            (&path.outcome, has_authority),
            (
                StatementOutcome::RuntimeError(RuntimeError::MissingResource { .. }),
                false
            ) | (
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                true
            )
        ));
    }
    assert_eq!(
        (
            KernelTermExport::machine_export_count(),
            KernelMatch::scalar_output_count()
        ),
        before
    );
}

/// Evaluate explicit initializers, then install and seal the complete array in
/// one declaration transition. Zero-filled gaps each take one retained run.
/// `declared`, the region's staged declaration of `name`, initialized from
/// `fill`. Its expressions are read at `entry`, the region's entry, which
/// the fresh block leaves unchanged, unless they name the array itself.
pub(super) fn construct_const(
    entry: &ExecutionState,
    declared: &ExecutionState,
    name: &BindingName,
    element_type: ProgramType,
    fill: &ZeroFill,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let slot = declared.locals.slot(name).expect("declared array slot");
    let bytes = fill.count.checked_mul(fill.stride);
    let cells = fill.cells.as_ref();
    let (Some(bytes), [cell]) = (bytes, cells) else {
        return Ok(vec![path(
            StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
            Vec::new().into(),
            Vec::new(),
        )]);
    };
    if declared
        .memory()
        .block_allocation_size(&slot.base)
        .and_then(crate::kernel::AllocationSize::constant_bytes)
        != Some(bytes)
        || element_type.byte_width() != fill.stride
        || cell.offset != 0
        || cell.value_type != element_type
    {
        return Ok(vec![path(
            StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
            Vec::new().into(),
            Vec::new(),
        )]);
    }
    let mut zero_obligations = Vec::new();
    let zero = crate::kernel::eval::coerce_program_value_to_type(
        cell.zero.old_form().clone(),
        element_type,
        &mut zero_obligations,
        &PureFactContext::new(),
    )
    .filter(|_| zero_obligations.is_empty());
    let Some(zero) = zero else {
        return Ok(vec![path(
            StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
            Vec::new().into(),
            Vec::new(),
        )]);
    };

    let mut paths = Vec::new();
    let mut mentioned = std::collections::BTreeSet::new();
    for expression in fill.expressions() {
        crate::kernel::termination::collect_program_expression_variables(
            expression,
            &mut mentioned,
        );
    }
    let evaluation_state = if mentioned.contains(name) {
        declared
    } else {
        entry
    };
    for evaluation in crate::kernel::functions::evaluate_retained_program_arguments_paths(
        evaluation_state,
        fill.expressions(),
        assumptions,
        budget,
        None,
    )? {
        let mut obligations = evaluation.obligations;
        let outcome = match evaluation.outcome {
            Some(FunctionOutcome::UndefinedBehavior(error)) => {
                StatementOutcome::UndefinedBehavior(error)
            }
            Some(FunctionOutcome::RuntimeError(error)) => StatementOutcome::RuntimeError(error),
            Some(_) => unreachable!("expression evaluation returns values or errors"),
            None => {
                let selected =
                    assumptions_with_path_context(assumptions, &evaluation.facts, &obligations);
                let build_runs = || {
                    let mut runs = Vec::new();
                    let mut next = 0;
                    let mut push_run = |start, count, value| {
                        if count != 0 {
                            runs.push(ConstantRun {
                                offset: start * fill.stride,
                                stride: fill.stride,
                                count,
                                value,
                            });
                        }
                    };
                    for ((index, _), value) in fill.written_elements.iter().zip(evaluation.values) {
                        crate::instrumentation::record_deterministic_work(1);
                        if *index < next || *index >= fill.count {
                            return None;
                        }
                        let value = crate::kernel::eval::coerce_program_value_to_type(
                            value.into_native(),
                            element_type,
                            &mut obligations,
                            &selected,
                        )?;
                        push_run(next, *index - next, zero.clone());
                        push_run(*index, 1, value);
                        next = *index + 1;
                    }
                    push_run(next, fill.count - next, zero.clone());
                    Some(runs)
                };
                match build_runs() {
                    Some(runs) => {
                        let memory = declared
                            .memory()
                            .clone()
                            .seed_fresh_declared_runs(slot, &runs)
                            .with_initialized_object(slot, bytes)
                            .freeze_declared_object(&slot.base, None);
                        let mut state = declared.clone();
                        state.set_memory(memory);
                        StatementOutcome::Normal(Box::new(note_declared_population_storage(
                            state, name,
                        )))
                    }
                    None => StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                }
            }
        };
        paths.push(path(outcome, evaluation.facts, obligations));
    }
    Ok(paths)
}
