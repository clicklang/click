use super::*;
use crate::kernel::borrows::{
    CheckedBorrowCallEvidenceSequence, empty_checked_borrow_evidence_sequence,
};
use crate::kernel::{MachineOperandView, StatementStoreSource};
#[cfg(test)]
mod aggregate_results;
mod byte_stores;
mod scalar_arrays;
#[cfg(test)]
mod unsigned_switch_tests;

#[cfg(test)]
pub(in crate::kernel) fn execute_execution_statement(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &PureFactContext,
) -> Option<StatementOutcome> {
    let paths = execute_execution_statement_paths(
        state,
        statement,
        assumptions,
        ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
        &mut ExecutionBudget::for_new_execution(),
    )
    .ok()?;
    let mut paths = paths.into_iter();
    let path = paths.next()?;
    if paths.next().is_some() {
        return None;
    }
    Some(path.outcome)
}

fn execute_create_closure(
    state: &ExecutionState,
    step: u32,
    closure: &str,
    captures: &[ProgramExpression],
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let Some(contract) = environment
        .get_function_contract(closure)
        .filter(|contract| contract.closure)
    else {
        return Ok(vec![StatementExecutionPath::new(
            StatementOutcome::RuntimeError(RuntimeError::FunctionContract(format!(
                "creating closure `{closure}` requires its checked contract"
            ))),
            Vec::new().into(),
            Vec::new(),
        )]);
    };
    super::super::functions::evaluate_program_arguments_paths(
        state,
        captures,
        assumptions,
        budget,
        Some(environment),
    )?
    .into_iter()
    .map(|path| {
        let ArgumentsPath {
            values,
            outcome,
            mut facts,
            obligations,
        } = path;
        let mut result = None;
        let outcome = match outcome {
            Some(FunctionOutcome::Throw { value, state }) => {
                StatementOutcome::Throw { value, state }
            }
            Some(FunctionOutcome::UndefinedBehavior(error)) => {
                StatementOutcome::UndefinedBehavior(error)
            }
            Some(FunctionOutcome::RuntimeError(error)) => StatementOutcome::RuntimeError(error),
            Some(FunctionOutcome::VerificationDiverges) => StatementOutcome::VerificationDiverges,
            Some(FunctionOutcome::Return { .. }) => {
                unreachable!("evaluating an operand does not return from its function")
            }
            None if values.len() != contract.interface().value_parameters().len()
                || values
                    .iter()
                    .zip(contract.interface().value_parameters())
                    .any(|(value, parameter)| value.program_type() != parameter.program_type()) =>
            {
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
            }
            None => {
                let value = super::super::functions::symbolic_call_result(
                    contract.function_pointer_type(),
                    budget.allocate_kernel_variable()?,
                );
                let mut arguments = vec![
                    Term::ExecutionState(Box::new(ExecutionState::new())),
                    Term::ProgramValue(value.clone().into()),
                ];
                arguments.extend(
                    values
                        .into_iter()
                        .map(|capture| Term::ProgramValue(capture.into())),
                );
                facts.push(ExecutionPureFact::certified(Proposition::Predicate {
                    name: contract.predicate_name(),
                    arguments,
                }));
                let mut next = state.clone();
                next.set_step_result(step, value.clone());
                result = Some(value);
                StatementOutcome::Normal(Box::new(next))
            }
        };
        Ok(StatementExecutionPath::new(outcome, facts, obligations).with_call_result(result))
    })
    .collect()
}

pub(in crate::kernel) fn execute_program_lvalue_assignment_paths(
    state: &ExecutionState,
    target: &ProgramExpression,
    value: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    execute_program_lvalue_assignment_paths_with_source(
        state,
        target,
        value,
        assumptions,
        budget,
        Default::default(),
    )
}

fn execute_program_lvalue_assignment_paths_with_source(
    state: &ExecutionState,
    target: &ProgramExpression,
    value: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    store_source: StatementStoreSource,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let bounds = assumptions
        .retains_required_obligations()
        .then(|| {
            let access = if retains_written_statement_domains(assumptions) {
                IndexedAccess::WrittenStore
            } else {
                IndexedAccess::ImplicitStore
            };
            indexed_access_bounds(state, target, access)
        })
        .flatten();
    // Use the bounds only while preparing this statement. The driver gets the
    // original input context and must prove the condition before publishing
    // the prepared successor.
    let conditional_context = bounds.as_ref().map(|[lower, upper]| {
        assumptions
            .clone()
            .assume_proposition(lower.clone())
            .assume_proposition(upper.clone())
    });
    let execution_assumptions = conditional_context.as_ref().unwrap_or(assumptions);
    let result_use = if bounds.is_none() && retains_written_statement_domains(assumptions) {
        retained_expression::PointerResultUse::IndexedWrite
    } else {
        retained_expression::PointerResultUse::Access
    };
    let mut paths = Vec::new();
    for target_path in evaluate_program_lvalue_paths_with_bounds(
        state,
        target,
        execution_assumptions,
        budget,
        result_use,
    )? {
        let LValuePath {
            outcome: target_outcome,
            facts: target_facts,
            obligations: target_obligations,
        } = target_path;

        let target_lvalue = match target_outcome {
            LValueOutcome::LValue(lvalue) => lvalue,
            LValueOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(undefined_behavior),
                    target_facts,
                    target_obligations,
                ));
                continue;
            }
            LValueOutcome::RuntimeError(error) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    target_facts,
                    target_obligations,
                ));
                continue;
            }
        };

        let value_assumptions =
            assumptions_with_path_context(assumptions, &target_facts, &target_obligations);
        let value_paths = {
            // A local can carry a comparison's 0-or-1 value without
            // splitting execution. A later condition test can still split.
            let _condition_value = (target_lvalue.value_type == ProgramType::Int32
                && matches!(target_lvalue.storage, LValueStorage::Local { .. })
                && matches!(
                    value,
                    ProgramExpression::Equal(..)
                        | ProgramExpression::NotEqual(..)
                        | ProgramExpression::LessThan(..)
                        | ProgramExpression::LessEqual(..)
                        | ProgramExpression::GreaterThan(..)
                        | ProgramExpression::GreaterEqual(..)
                ))
            .then(super::ConditionValueScope::enter);
            evaluate_expression_value_paths(state, value, &value_assumptions, budget)?
        };
        for value_path in value_paths {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                &target_facts,
                &target_obligations,
                &value_path.facts,
                &value_path.obligations,
                assumptions,
            ) else {
                continue;
            };

            match value_path.outcome {
                ExpressionOutcome::Value(stored) => {
                    let mut successors = write_program_lvalue_paths_for_initialization(
                        state,
                        target_lvalue.clone(),
                        stored,
                        facts,
                        obligations,
                        execution_assumptions,
                        budget,
                        false,
                        store_source.clone(),
                    )?;
                    if target_lvalue.value_type == ProgramType::UInt8
                        && !target_lvalue.is_volatile()
                    {
                        byte_stores::record(state, target, value, &mut successors);
                    }
                    paths.extend(successors);
                }
                ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::UndefinedBehavior(undefined_behavior),
                        facts,
                        obligations,
                    ))
                }
                ExpressionOutcome::RuntimeError(error) => paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    facts,
                    obligations,
                )),
            }
        }
    }
    if let Some(bounds) = bounds {
        let requirement =
            indexed_store_requirement(bounds, retains_written_statement_domains(assumptions));
        for path in &mut paths {
            path.obligations.push(requirement.clone());
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(super) fn indexed_store_requirement(
    [lower, upper]: [Proposition; 2],
    at_entry: bool,
) -> ProofObligation {
    ProofObligation::verification_condition(Proposition::And(Box::new(lower), Box::new(upper)))
        .with_context("indexed store requires an in-bounds index")
        .with_statement_entry_required(at_entry)
}

fn execute_program_lvalue_update_paths(
    state: &ExecutionState,
    target: &ProgramExpression,
    operator: UpdateOperator,
    operand: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let source = match target {
        ProgramExpression::TypedLoad { source, .. } => source.as_ref(),
        _ => None,
    };
    let bounds = retains_written_statement_domains(assumptions)
        .then(|| indexed_access_bounds(state, target, IndexedAccess::WrittenStore))
        .flatten();
    let conditional_context = bounds.as_ref().map(|[lower, upper]| {
        assumptions
            .clone()
            .assume_proposition(lower.clone())
            .assume_proposition(upper.clone())
    });
    let assumptions = conditional_context.as_ref().unwrap_or(assumptions);
    let result_use = if bounds.is_none() && retains_written_statement_domains(assumptions) {
        retained_expression::PointerResultUse::IndexedWrite
    } else {
        retained_expression::PointerResultUse::Access
    };
    let mut paths = Vec::new();
    for target_path in
        evaluate_program_lvalue_paths_with_bounds(state, target, assumptions, budget, result_use)?
    {
        let LValuePath {
            outcome,
            facts,
            obligations,
        } = target_path;
        let LValueOutcome::LValue(lvalue) = outcome else {
            let outcome = match outcome {
                LValueOutcome::UndefinedBehavior(error) => {
                    StatementOutcome::UndefinedBehavior(error)
                }
                LValueOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                LValueOutcome::LValue(_) => unreachable!(),
            };
            paths.push(StatementExecutionPath::new(outcome, facts, obligations));
            continue;
        };
        let supported_integer_update = lvalue.value_type.is_integer_up_to_64_bits();
        let supported_float_update = matches!(
            (lvalue.value_type, operator),
            (
                ProgramType::Float32 | ProgramType::Float64,
                UpdateOperator::Add
            ) | (
                ProgramType::Float32 | ProgramType::Float64,
                UpdateOperator::Subtract
            ) | (
                ProgramType::Float32 | ProgramType::Float64,
                UpdateOperator::Multiply
            ) | (
                ProgramType::Float32 | ProgramType::Float64,
                UpdateOperator::Divide
            )
        );
        // A struct pointer can share a scalar pointer's kernel type.
        // Require the C access class to name a scalar pointee before using
        // the kernel type's stride.
        let supported_pointer_update =
            matches!(operator, UpdateOperator::Add | UpdateOperator::Subtract)
                && lvalue.value_type.pointee_type().is_some()
                && matches!(
                    lvalue
                        .access_class
                        .as_ref()
                        .and_then(crate::kernel::effective_type::CAccessClass::pointee),
                    Some(crate::kernel::effective_type::CAccessClass::Scalar(_))
                );
        if !supported_integer_update && !supported_float_update && !supported_pointer_update {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts,
                obligations,
            ));
            continue;
        }

        for current_path in read_retained_lvalue_paths(
            state,
            LValueOutcome::LValue(lvalue.clone()),
            facts,
            obligations,
            source,
            assumptions,
            budget,
        )? {
            let ExpressionPath {
                outcome: current_outcome,
                facts: current_facts,
                obligations: current_obligations,
            } = current_path;
            let ExpressionOutcome::Value(current) = current_outcome else {
                let outcome = match current_outcome {
                    ExpressionOutcome::UndefinedBehavior(error) => {
                        StatementOutcome::UndefinedBehavior(error)
                    }
                    ExpressionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                    ExpressionOutcome::Value(_) => unreachable!(),
                };
                paths.push(StatementExecutionPath::new(
                    outcome,
                    current_facts,
                    current_obligations,
                ));
                continue;
            };

            let operand_assumptions =
                assumptions_with_path_context(assumptions, &current_facts, &current_obligations);
            for operand_path in
                evaluate_expression_value_paths(state, operand, &operand_assumptions, budget)?
            {
                let ExpressionPath {
                    outcome: operand_outcome,
                    facts: operand_facts,
                    obligations: operand_obligations,
                } = operand_path;
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                    &current_facts,
                    &current_obligations,
                    &operand_facts,
                    &operand_obligations,
                    assumptions,
                ) else {
                    continue;
                };
                let ExpressionOutcome::Value(operand_value) = operand_outcome else {
                    let outcome = match operand_outcome {
                        ExpressionOutcome::UndefinedBehavior(error) => {
                            StatementOutcome::UndefinedBehavior(error)
                        }
                        ExpressionOutcome::RuntimeError(error) => {
                            StatementOutcome::RuntimeError(error)
                        }
                        ExpressionOutcome::Value(_) => unreachable!(),
                    };
                    paths.push(StatementExecutionPath::new(outcome, facts, obligations));
                    continue;
                };

                if supported_pointer_update
                    && operand_value.program_type() != ProgramType::Bool
                    && !operand_value
                        .written_machine()
                        .is_some_and(|(format, _)| format.carrier_bytes() <= 8)
                {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts,
                        obligations,
                    ));
                    continue;
                }
                let update_expression = program_update_expression(
                    operator,
                    ProgramExpression::value(current.clone()),
                    ProgramExpression::value(operand_value),
                );
                let update_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                for result_path in evaluate_expression_value_paths(
                    state,
                    &update_expression,
                    &update_assumptions,
                    budget,
                )? {
                    let ExpressionPath {
                        outcome,
                        facts: result_facts,
                        obligations: result_obligations,
                    } = result_path;
                    let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                        &facts,
                        &obligations,
                        &result_facts,
                        &result_obligations,
                        assumptions,
                    ) else {
                        continue;
                    };
                    match outcome {
                        ExpressionOutcome::Value(value) => {
                            paths.extend(write_program_lvalue_paths_for_initialization(
                                state,
                                lvalue.clone(),
                                value,
                                facts,
                                obligations,
                                assumptions,
                                budget,
                                false,
                                Default::default(),
                            )?)
                        }
                        ExpressionOutcome::UndefinedBehavior(error) => {
                            paths.push(StatementExecutionPath::new(
                                StatementOutcome::UndefinedBehavior(error),
                                facts,
                                obligations,
                            ))
                        }
                        ExpressionOutcome::RuntimeError(error) => {
                            paths.push(StatementExecutionPath::new(
                                StatementOutcome::RuntimeError(error),
                                facts,
                                obligations,
                            ))
                        }
                    }
                }
            }
        }
    }
    if let Some(bounds) = bounds {
        let requirement = indexed_store_requirement(bounds, true);
        for path in &mut paths {
            path.obligations.push(requirement.clone());
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn program_update_expression(
    operator: UpdateOperator,
    left: ProgramExpression,
    right: ProgramExpression,
) -> ProgramExpression {
    let left = Box::new(left);
    let right = Box::new(right);
    match operator {
        UpdateOperator::Add => ProgramExpression::Add(left, right),
        UpdateOperator::Subtract => ProgramExpression::Subtract(left, right),
        UpdateOperator::Multiply => ProgramExpression::Multiply(left, right),
        UpdateOperator::Divide => ProgramExpression::Divide(left, right),
        UpdateOperator::Remainder => ProgramExpression::Remainder(left, right),
        UpdateOperator::ShiftLeft => ProgramExpression::ShiftLeft(left, right),
        UpdateOperator::ShiftRight => ProgramExpression::ShiftRight(left, right),
        UpdateOperator::BitwiseAnd => ProgramExpression::BitwiseAnd(left, right),
        UpdateOperator::BitwiseOr => ProgramExpression::BitwiseOr(left, right),
        UpdateOperator::BitwiseXor => ProgramExpression::BitwiseXor(left, right),
    }
}

/// The storage `bytes` long at `pointer`: one element of a concrete size,
/// or the bytes of a symbolic one.
fn storage_range(pointer: &Address, bytes: crate::kernel::LayoutSize) -> MemoryRange {
    match bytes.bytes() {
        // A zero-sized object's storage is the empty range: it holds no
        // byte, so writing it touches nothing.
        Some(0) => MemoryRange::object(pointer.clone(), crate::kernel::LayoutSize::Bytes(0)),
        Some(bytes) => MemoryRange::from_bound_operands(
            pointer.clone(),
            0u32.into(),
            1u32.into(),
            bytes,
            crate::kernel::RangeIndexKind::Int32,
        ),
        // An object of abstract size is requested as its declaration owns it.
        None => MemoryRange::object(pointer.clone(), bytes),
    }
}

pub(in crate::kernel) fn memory_write_storage_outcome(
    state: &ExecutionState,
    pointer: &Address,
    bytes: impl Into<crate::kernel::LayoutSize>,
    assumptions: &PureFactContext,
) -> Option<StatementOutcome> {
    let range = storage_range(pointer, bytes.into());
    if let Some(error) = super::super::mutexes::storage_write_refusal(state, &range, assumptions) {
        return Some(StatementOutcome::RuntimeError(error));
    }
    memory_write_ownership_outcome(state, range, assumptions)
}

/// Scalar writes report borrow separation as an obligation. The driver chooses
/// its explicit proof or ordinary solve; this operation never searches borrows.
fn memory_write_obligation_outcome(
    state: &ExecutionState,
    range: &MemoryRange,
    storage_pointer: &Address,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
) -> Option<StatementOutcome> {
    let storage_range = range.with_base(storage_pointer.clone());
    if let Some(error) =
        super::super::mutexes::storage_write_refusal(state, &storage_range, assumptions)
    {
        return Some(StatementOutcome::RuntimeError(error));
    }
    require_write_borrow_separation(state, range, obligations);
    memory_write_ownership_outcome(state, storage_range, assumptions)
}

fn require_write_borrow_separation(
    state: &ExecutionState,
    range: &MemoryRange,
    obligations: &mut Vec<ProofObligation>,
) {
    if let Some(requirement) = state
        .borrow_ledger()
        .and_then(|ledger| ledger.memory_access_requirement(range))
    {
        obligations
            .push(ProofObligation::verification_condition(requirement).with_live_view_write());
    }
}

fn memory_write_ownership_outcome(
    state: &ExecutionState,
    range: MemoryRange,
    assumptions: &PureFactContext,
) -> Option<StatementOutcome> {
    let pointer = range.base();
    let held = || match range.single_element_width() {
        Some(bytes) => state
            .resources()
            .memory_write_range(pointer, bytes, assumptions)
            .is_some(),
        // A value of an abstract type is written whole: its object.
        None => state
            .resources()
            .permits_object_access(&range, true, assumptions),
    };
    // An index whose bound is still an obligation has no covering owner yet.
    // Owning the whole object decides it: the obligation keeps it inside.
    let whole_object_held = || {
        state
            .memory()
            .block_allocation_size(&pointer.base)
            .is_some_and(|bytes| {
                let start = Address::new(pointer.base.clone(), AddressOffset::constant(0));
                state.resources().permits_object_access(
                    &bytes.local_storage_range(start),
                    true,
                    assumptions,
                )
            })
    };
    if state.memory().store_requires_held_owner(pointer) && !held() && !whole_object_held() {
        return Some(StatementOutcome::RuntimeError(
            RuntimeError::MissingResource {
                resource: Box::new(ResourceFact::own_memory(range)),
            },
        ));
    }
    None
}

fn write_program_lvalue_paths_for_initialization(
    state: &ExecutionState,
    lvalue: LValue,
    value: ExecutionValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    initialization: bool,
    store_source: StatementStoreSource,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    if lvalue.is_constant() && !initialization {
        return Ok(vec![StatementExecutionPath::new(
            StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
            facts,
            obligations,
        )]);
    }
    let mut obligations = obligations;
    let effective_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
    // The current owned resource composition is proof authority for memory
    // separation even when callers retain only surface-synthesizable pure facts.
    // Attach its compact carrier directly while executing a write instead of
    // depending on eagerly materialized pair propositions.
    // A same-type value copy to a local whose address is never taken
    // cannot use separation evidence from other owned resources. Its backing
    // cell, if any, is private. Copying a pointer does not access its pointee;
    // all qualifier, ownership, and borrow checks below still run.
    let direct_local_copy = value.program_type() == lvalue.value_type
        && matches!(&lvalue.storage, LValueStorage::Local { name }
            if state.locals.slot(name).is_none_or(|pointer|
                crate::kernel::block_is_never_address_taken_local(&pointer.base)));
    let effective_assumptions = if direct_local_copy {
        effective_assumptions
    } else {
        // The store is separated by what the writer owns now, not by every
        // composition stated earlier on the path.
        let owner = current_store_owner(state, &effective_assumptions);
        effective_assumptions.with_store_owner(owner)
    };
    let mut facts = facts;
    let constant = lvalue.is_constant();
    let is_volatile = lvalue.is_volatile();
    let value_type = lvalue.value_type;
    let pointee_volatile = lvalue.pointee_is_volatile();
    let pointee_constant = lvalue.pointee_is_constant();

    let volatile_pointer = is_volatile.then(|| lvalue.pointer(state)).flatten();
    // Storing a freed pointer moves it without using it, but an implicit
    // conversion to `_Bool` (or any non-pointer type) tests its value; see
    // `freed_pointer_use`.
    if !lvalue.value_type.is_thin_pointer()
        && let Some(undefined_behavior) =
            retained_expression::freed_expression_value_pointer_use(state, &value, assumptions)
    {
        return Ok(vec![StatementExecutionPath::new(
            StatementOutcome::UndefinedBehavior(undefined_behavior),
            facts,
            obligations,
        )]);
    }
    let value = if value.shared().is_some()
        && value
            .program_type()
            .can_reuse_shared_value_as(lvalue.value_type)
    {
        value
    } else {
        let Some(converted) = crate::kernel::eval::coerce_program_value_to_type(
            value.native().into_owned(),
            lvalue.value_type,
            &mut obligations,
            &effective_assumptions,
        ) else {
            return Ok(vec![StatementExecutionPath::new(
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts,
                obligations,
            )]);
        };
        if converted.program_type().is_thin_pointer() {
            value.retain_checked_pointer(converted)
        } else {
            converted.into()
        }
    };

    let lvalue_access_provenance = lvalue.provenance.as_ref().map(|root| {
        (
            root,
            lvalue
                .array
                .as_ref()
                .and_then(crate::kernel::primitives::ArrayObject::opaque_owner),
        )
    });
    let lvalue_opaque_named = !lvalue.bounds_known() && lvalue.bounds_owner().is_some();
    let lvalue_bounds = lvalue.bounds().cloned();
    let lvalue_bounds_owner = lvalue.bounds_owner().cloned();
    let lvalue_domain_source = crate::kernel::assumptions::PointerDomainSource::Retained {
        bounds: lvalue_bounds.as_ref(),
        known: lvalue.bounds_known(),
        opaque: lvalue_bounds_owner.as_ref(),
    };
    let lvalue_value_type = lvalue.value_type;
    let lvalue_classes = (lvalue.access_class(), lvalue.object_class());
    match lvalue.storage {
        // A local of a named type holds its value in its binding. A parameter
        // whose address the body takes also has a block in the call's frame,
        // which a borrow of it reads. A declared local's block is only its
        // lifetime: one that is borrowed is an object in memory and does not
        // come here.
        LValueStorage::Local { name } if matches!(lvalue_value_type, ProgramType::Parameter(_)) => {
            let mut state = state.clone();
            if state
                .locals
                .slot(&name)
                .is_some_and(|slot| slot.base.starts_with("local:frame:"))
            {
                stage_retained_stack_local(&mut state, &name, &value);
            }
            state
                .locals
                .set_typed(name, value.into_native(), lvalue_value_type);
            Ok(vec![StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(state)),
                facts,
                obligations,
            )])
        }
        LValueStorage::Local { name } => {
            if let Some(pointer) = state.locals.slot(&name)
                && let Some(refusal) = subobject_access_refusal(
                    pointer,
                    lvalue_domain_source,
                    crate::kernel::AccessExtent::of_type(lvalue_value_type),
                    &facts,
                    &obligations,
                    &effective_assumptions,
                )
            {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(refusal),
                    facts,
                    obligations,
                )]);
            }
            if state
                .pending_thread_create
                .as_ref()
                .is_some_and(|pending| pending.protects_local(state, &name))
            {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                        "pending pthread create permits only external disjoint stores".to_string(),
                    )),
                    facts,
                    obligations,
                )]);
            }
            if let Some(pointer) = state.locals.slot(&name)
                && lvalue.provenance.as_ref().is_some_and(|origin| {
                    !effective_assumptions.provenance_equal(origin, &pointer.object_identity())
                        || lvalue_opaque_named
                })
                && state
                    .resources()
                    .designated_memory_write_range(
                        pointer,
                        lvalue_access_provenance,
                        value.program_type().byte_width(),
                        &effective_assumptions,
                    )
                    .is_none()
            {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                        resource: Box::new(ResourceFact::own_memory(
                            MemoryRange::from_bound_operands(
                                pointer.clone(),
                                0u32.into(),
                                1u32.into(),
                                value.program_type().byte_width(),
                                crate::kernel::RangeIndexKind::Int32,
                            ),
                        )),
                    }),
                    facts,
                    obligations,
                )]);
            }
            if let Some(pointer) = state.locals.slot(&name) {
                let bytes = value.program_type().byte_width();
                let outcome = if !state.memory().has_block(&pointer.base)
                    || crate::kernel::block_is_never_address_taken_local(&pointer.base)
                    || (initialization && pointer.base.is_local_block())
                {
                    memory_write_storage_outcome(state, pointer, bytes, &effective_assumptions)
                        .or_else(|| {
                            state
                                .automatic_storage_borrow_refusal(&pointer.base)
                                .map(StatementOutcome::RuntimeError)
                        })
                } else {
                    // Name the declared slot with the same carrier as `&name`.
                    let range = MemoryRange::from_pointer_value(
                        &Pointer::new(pointer.clone(), ProgramType::Void.ptr()),
                        &crate::kernel::KernelTerm::int32_literal(0),
                        &crate::kernel::KernelTerm::int32_literal(1),
                        bytes,
                    );
                    memory_write_obligation_outcome(
                        state,
                        &range,
                        pointer,
                        &effective_assumptions,
                        &mut obligations,
                    )
                };
                if let Some(outcome) = outcome {
                    return Ok(vec![StatementExecutionPath::new(
                        outcome,
                        facts,
                        obligations,
                    )]);
                }
            }
            let mut state = state.clone();
            stage_retained_stack_local(&mut state, &name, &value);
            if let Some(pointer) = volatile_pointer {
                facts.push(volatile_access_fact(
                    budget,
                    VolatileAccessKind::Write,
                    pointer,
                    value_type,
                    value.clone(),
                )?);
            }
            state.locals.set_retained_typed_with_all_qualifiers(
                name,
                value,
                value_type,
                is_volatile,
                pointee_volatile,
                constant,
                pointee_constant,
            );
            Ok(vec![StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(state)),
                facts,
                obligations,
            )])
        }
        LValueStorage::Memory { pointer } => {
            // A _Bool store performs the conversion to zero or one. A
            // character store to the same storage would bypass it.
            if lvalue_value_type != ProgramType::Bool
                && state.memory().has_boolean_cell_type(&pointer)
            {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    facts,
                    obligations,
                )]);
            }
            let retained_direct = value
                .shared()
                .filter(|root| {
                    root.ty() == &KernelType::Bool
                        || matches!(root.ty(), KernelType::Algebraic(_))
                        || FloatOperandView::from_shared(root).is_some()
                })
                .cloned();
            let retained_pointer = value
                .shared()
                .filter(|root| root.pointer_payload().is_some())
                .cloned();
            // The bit-field producer computes a different, combined byte below.
            // Ordinary writes keep their already-coerced execution operand.
            let retained_volatile_value = (is_volatile
                && !matches!(
                    &lvalue_classes.0,
                    Some(crate::kernel::effective_type::CAccessClass::BitFieldByte(_))
                ))
            .then(|| value.clone());
            // The borrow obligation names the evaluated source lvalue. Keep its
            // address before storage chooses an equivalent owner's coordinates.
            let source_pointer = pointer.clone();
            if let Some(refusal) = subobject_access_refusal(
                &pointer,
                lvalue_domain_source,
                crate::kernel::AccessExtent::of_type(lvalue_value_type),
                &facts,
                &obligations,
                &effective_assumptions,
            )
            .or_else(|| {
                effective_type_refusal_of(
                    state.memory(),
                    &pointer,
                    lvalue_classes.0.clone(),
                    lvalue_classes.1.clone(),
                    AccessKind::Write,
                )
            }) {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(refusal),
                    facts,
                    obligations,
                )]);
            }
            let pointer = resolve_local_pointer_alias(state, &pointer, &effective_assumptions);
            if state.pending_thread_create.is_some() && !is_external_memory_pointer(&pointer) {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                        "pending pthread create permits only external disjoint stores".to_string(),
                    )),
                    facts,
                    obligations,
                )]);
            }
            if state.memory().is_in_reallocating_block(&pointer) {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::UnresolvedAllocationOutcome),
                    facts,
                    obligations,
                )]);
            }
            if state.memory().is_ended_local_address(&pointer) {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
                    facts,
                    obligations,
                )]);
            }
            if state
                .memory()
                .is_deallocated_heap_address(&pointer, assumptions)
            {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
                    facts,
                    obligations,
                )]);
            }
            if state.memory().is_read_only_block(&pointer.base) {
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
                    facts,
                    obligations,
                )]);
            }
            // Heap effective-type tracking and the pending-thread journal still
            // consume native values. Ordinary signed reads can stay retained.
            let value = if !matches!(pointer.base, AddressBase::Heap(_))
                && state.pending_thread_create.is_none()
                && let Some(read) = StoredMemoryValue::from_registered_signed_read(&value)
            {
                CertifiedStoreValue::RegisteredInt64Read(read)
            } else {
                CertifiedStoreValue::Native(value.into_native())
            };
            let is_external = is_external_memory_pointer(&pointer)
                || lvalue.provenance.as_ref().is_some_and(|origin| {
                    !effective_assumptions.provenance_equal(origin, &pointer.object_identity())
                        || lvalue_opaque_named
                });
            // A value of an abstract type is written whole: its object.
            let abstract_object = matches!(value.program_type(),
                ProgramType::Parameter(parameter) if parameter.has_abstract_size());
            let mut failed_bound = None;
            let authorized_range = (is_external && !abstract_object)
                .then(|| {
                    state.resources().designated_memory_write_range_with_bound(
                        &pointer,
                        lvalue_access_provenance,
                        value.byte_width(),
                        &effective_assumptions,
                        Some(&mut failed_bound),
                    )
                })
                .flatten()
                .cloned();
            let has_external_write_resource = is_external
                && if abstract_object {
                    state.resources().permits_object_access(
                        &MemoryRange::access(pointer.clone(), value.program_type()),
                        true,
                        &effective_assumptions,
                    )
                } else {
                    authorized_range.is_some()
                };
            // Keep the checked owner's base for a captured external address
            // without an explicit additive spine. Ordinary source addresses
            // retain their typed field/index coordinates, which subsequent
            // loads use to find the stored cell.
            // The graph supplies an equal address, while the owner and exact
            // byte coverage above remain the authorization. This spelling
            // lets subsequent frame checks identify the same backing member.
            // A loaded pointer's displacement is such a spine: the read is
            // its base, as `parent->right` is a field of `parent`.
            // A local's own address stays: the local's value is found by it.
            let pointer = authorized_range
                .as_ref()
                .filter(|_| {
                    !pointer.base.is_local_block()
                        && !matches!(pointer.offset.view(), OffsetView::Add(..))
                        && !matches!(pointer.base, AddressBase::Load(_))
                })
                .and_then(|range| {
                    effective_assumptions
                        .equality_graph
                        .pointer_at_base(&pointer, range.base())
                })
                .unwrap_or(pointer);

            if is_external && !has_external_write_resource {
                let missing = MemoryRange::access(pointer.clone(), value.program_type());
                // A live mutex holds storage its initialization consumed;
                // name it rather than the missing ownership.
                let error = crate::kernel::mutexes::consumed_storage_refusal(
                    state,
                    &missing,
                    &effective_assumptions,
                )
                .unwrap_or_else(|| {
                    let resource = Box::new(ResourceFact::own_memory(missing));
                    match failed_bound {
                        Some(bound) => RuntimeError::WriteBound {
                            resource,
                            bound: Box::new(bound),
                        },
                        None => RuntimeError::MissingResource { resource },
                    }
                });
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    facts,
                    obligations,
                )]);
            }
            // Ownership was established above. Borrow separation is a proof
            // obligation for the driver, not an alias search during the store.
            let mut write_range = MemoryRange::access(source_pointer, value.program_type())
                .with_bounds_owner(
                    lvalue
                        .array
                        .as_ref()
                        .and_then(|array| array.owner().cloned()),
                    lvalue.array.as_ref().is_some_and(|array| array.is_known()),
                )
                .with_typed_carrier();
            if let Some(provenance) = &lvalue.provenance {
                write_range = write_range.with_provenance(provenance.clone());
            }
            if let Some(outcome) = memory_write_obligation_outcome(
                state,
                &write_range,
                &pointer,
                &effective_assumptions,
                &mut obligations,
            ) {
                return Ok(vec![StatementExecutionPath::new(
                    outcome,
                    facts,
                    obligations,
                )]);
            }
            let obligations = if has_external_write_resource {
                obligations
            } else {
                let Some(obligations) = add_memory_store_obligation(
                    state,
                    &pointer,
                    &value,
                    obligations,
                    &effective_assumptions,
                ) else {
                    return Ok(Vec::new());
                };
                obligations
            };
            let value = if let Some(crate::kernel::effective_type::CAccessClass::BitFieldByte(
                mask,
            )) = &lvalue_classes.0
            {
                let CertifiedStoreValue::Native(ProgramValue::UInt8(incoming)) = value else {
                    unreachable!("bit-field byte store has type uint8");
                };
                if !pointer.base.is_local_block() || !state.memory().access_in_bounds(&pointer, 1) {
                    return Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
                        facts,
                        obligations,
                    )]);
                }
                let mask = mask.get();
                let initialized = &state.memory().heap.initialized;
                let partial = initialized.partial_byte(&pointer);
                let old_full = super::byte_view::known_integer_byte(
                    state.memory(),
                    &pointer,
                    budget.program_byte_order(),
                );
                let before = if old_full.is_some() {
                    u8::MAX
                } else {
                    initialized.mask_at(&pointer)
                };
                let preserve = before & !mask;
                let written = super::byte_view::mask_byte(incoming, mask);
                let combined = if preserve == 0 {
                    written
                } else if let Some(old) = old_full.or_else(|| {
                    let ProgramValue::UInt8(value) = partial?.value.as_ref()? else {
                        return None;
                    };
                    Some(value.clone())
                }) {
                    super::byte_view::merge_byte_bits(
                        super::byte_view::mask_byte(old, preserve),
                        written,
                    )
                } else {
                    return Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                            "bit-field update requires the retained value of the other initialized bits in its byte".into(),
                        )),
                        facts,
                        obligations,
                    )]);
                };
                let value = ProgramValue::UInt8(combined);
                if before | mask != u8::MAX {
                    let mut state = state.clone();
                    let memory = state.memory().clone().store_partial_byte(
                        pointer,
                        before | mask,
                        value,
                        &effective_assumptions,
                    );
                    state.set_memory(memory);
                    return Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::Normal(Box::new(state)),
                        facts,
                        obligations,
                    )]);
                }
                CertifiedStoreValue::Native(value)
            } else {
                value
            };
            // A one-byte store inside a wider integer cell updates that cell's
            // little-endian representation in place. The transition is then
            // exactly a store of the updated wider value at the cell's own
            // address: that is what the memory, its derivation edge, the
            // certified store record, and the local refresh below describe.
            // With no byte view the store writes its own cell and forgets the
            // wider one, as before.
            let (written_pointer, written_value) = match &value {
                CertifiedStoreValue::Native(native) => {
                    let assembled = if native.byte_width() == 1
                        && let Some(cell) = containing_integer_cell(
                            state.memory(),
                            &pointer,
                            budget.program_byte_order(),
                        )
                        && let Some(updated) = integer_cell_with_byte(&cell, native)
                    {
                        Some((cell.pointer, updated))
                    } else {
                        assemble_declared_uint32_after_byte_store(
                            state.memory(),
                            &pointer,
                            native,
                            budget.program_byte_order(),
                        )
                    };
                    assembled.map_or_else(
                        || (pointer.clone(), value.clone()),
                        |(pointer, value)| (pointer, CertifiedStoreValue::Native(value)),
                    )
                }
                CertifiedStoreValue::RegisteredInt64Read(_) => (pointer.clone(), value.clone()),
            };
            // A store to a guard cell of an iterated ownership fact is
            // permitted only where the fact claims nothing at that index
            // (`crate::kernel::iterated`); the plan respells the fact so the
            // write itself names a hole, and settles the hole afterwards.
            let iterated_plan = match crate::kernel::plan_iterated_guard_store(
                state,
                &written_pointer,
                &written_value,
                &effective_assumptions,
            ) {
                Ok(plan) => plan,
                Err(message) => {
                    return Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(RuntimeError::FunctionContract(message)),
                        facts,
                        obligations,
                    )]);
                }
            };
            let before_memory = state.memory().clone();
            let mut state = state.clone();
            if !iterated_plan.is_empty() {
                match iterated_plan.before_store(
                    state
                        .resources()
                        .fork_with_equalities(&effective_assumptions),
                ) {
                    Ok(resources) => state = state.with_resource_context(resources),
                    Err(message) => {
                        return Ok(vec![StatementExecutionPath::new(
                            StatementOutcome::RuntimeError(RuntimeError::FunctionContract(message)),
                            facts,
                            obligations,
                        )]);
                    }
                }
            }
            // Cells a held folded instance owns one body layer down are kept
            // by the same partition law as cells of a flat member; the
            // composition that says so is assumed for this store and kept as
            // a path fact, so every later route that re-asks this store's
            // framing reads the same members
            // (`functions::store_opened_instance_composition`).
            let mut facts = facts;
            let effective_assumptions =
                match crate::kernel::functions::store_opened_instance_composition(
                    &state,
                    &written_pointer,
                    written_value.byte_width(),
                    &effective_assumptions,
                ) {
                    Some(opened) => {
                        facts.push(ExecutionPureFact::new(Proposition::ResourceComposition(
                            opened.clone(),
                        )));
                        effective_assumptions.with_additional_store_owner(opened)
                    }
                    None => effective_assumptions,
                };
            let retained_written: StoredMemoryValue = match &written_value {
                CertifiedStoreValue::RegisteredInt64Read(read) => read.clone(),
                CertifiedStoreValue::Native(native) => {
                    if let Some(root) = retained_direct
                        && ExecutionValue::Shared(root.clone()).program_type()
                            == native.program_type()
                    {
                        // Byte assembly produces an integer. An unchanged Boolean,
                        // algebraic or float type keeps the original selected producer.
                        ExecutionValue::Shared(root).into()
                    } else {
                        match retained_pointer {
                            Some(root) => {
                                ExecutionValue::Shared(root).retain_checked_pointer(native.clone())
                            }
                            None => ExecutionValue::from(native.clone()).retain_pointer_result(),
                        }
                        .into()
                    }
                }
            };
            let cache_owner = authorized_range.as_ref().filter(|_| {
                written_pointer == pointer && written_value.byte_width() == value.byte_width()
            });
            let mut next_memory = state.memory().clone().store_retained_classed_with_context(
                written_pointer.clone(),
                retained_written,
                &effective_assumptions,
                lvalue_classes
                    .0
                    .as_ref()
                    .and_then(|class| class.effective_type_of_store()),
                cache_owner,
            );
            // A value of unknown size that is all a clause left unwritten
            // leaves none of it so.
            let extent = crate::kernel::AccessExtent::of_type(written_value.program_type());
            if matches!(extent, crate::kernel::AccessExtent::Object(_))
                && next_memory.has_unwritten_objects()
                && let Some(object) = state.resources().whole_unwritten_clause(
                    &written_pointer,
                    &MemoryRange::of_access(&written_pointer, extent),
                )
            {
                next_memory = next_memory.without_uninitialized_object(&object);
            }
            let before = state.clone();
            state.set_memory_with_checked_stores(next_memory, true);
            if let Some(bytes) = extent.bytes() {
                state.note_kept_by_store(&before, written_pointer.clone(), bytes);
            }
            if !iterated_plan.is_empty() {
                match iterated_plan.after_store(
                    state
                        .resources()
                        .fork_with_equalities(&effective_assumptions),
                ) {
                    Ok(resources) => state = state.with_resource_context(resources),
                    Err(message) => {
                        return Ok(vec![StatementExecutionPath::new(
                            StatementOutcome::RuntimeError(RuntimeError::FunctionContract(message)),
                            facts,
                            obligations,
                        )]);
                    }
                }
            }
            if let Some(pending) = &state.pending_thread_create {
                let CertifiedStoreValue::Native(native) = &written_value else {
                    unreachable!("thread stores preserve their replay payload");
                };
                state.pending_thread_create = Some(pending.with_delta(
                    super::super::threads::PendingThreadMemoryDelta::Store {
                        pointer: written_pointer.clone(),
                        value: native.clone(),
                    },
                ));
            }
            let mut facts = facts;
            let mut store_fact = ExecutionPureFact::certified_store(
                before_memory,
                state.program_point(),
                written_pointer.clone(),
                written_value.clone(),
                authorized_range,
            );
            let certificate = store_fact
                .certified_store
                .as_mut()
                .expect("fresh store certificate");
            certificate.source = store_source.clone();
            let source_address = write_range.base();
            if !is_volatile
                && written_value.program_type() == ProgramType::UInt32
                && source_address.base == AddressBase::ExternalArgument
                && source_address.offset.is_shallow()
            {
                certificate.source_address = Some(source_address.clone());
            }
            facts.push(store_fact);
            // The checked store establishes the complete pointer value at
            // this exact state. Retain its read equation so congruence
            // can use a different, proven-equal address spelling without
            // re-running store resolution at the subsequent read.
            if let CertifiedStoreValue::Native(ProgramValue::Pointer(stored)) = &written_value {
                let point = state.program_point();
                let value_type = stored.program_type();
                let read = if let Some(version) =
                    point.indexed_typed_version(&written_pointer, value_type)
                {
                    Pointer::from_point_read(version, value_type, &written_pointer)
                } else {
                    Pointer::new(
                        Address::loaded_value_at(&point, &written_pointer),
                        value_type,
                    )
                };
                facts.push(ExecutionPureFact::logical_pointer_value_equation(
                    stored.clone(),
                    read,
                ));
            }
            // For an abstract store the owned span is sizeof(T). The
            // carrier's fixed width cannot identify that owner, so using
            // it here would forget locals owned separately from the store.
            refresh_scalar_local_after_memory_store(
                &mut state,
                &written_pointer,
                crate::kernel::AccessExtent::of_type(written_value.program_type()),
                &effective_assumptions,
            );
            if is_volatile {
                facts.push(volatile_access_fact(
                    budget,
                    VolatileAccessKind::Write,
                    pointer,
                    value_type,
                    retained_volatile_value.unwrap_or_else(|| {
                        let CertifiedStoreValue::Native(native) = value else {
                            unreachable!("volatile signed reads preserve their execution operand");
                        };
                        native.into()
                    }),
                )?);
            }
            Ok(vec![StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(state)),
                facts,
                obligations,
            )])
        }
    }
}

#[test]
fn assignment_certifies_the_registered_signed_operand_without_exporting_it() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int64;
    let ty = format.program_type();
    let kind = LoadKind::of_type(ty).unwrap();
    let target = SymbolicMemory::local_pointer("signed_store_target");
    let source = Address::symbolic(Variable(1_089_011));
    let unowned = ExecutionState::new().with_memory(
        SymbolicMemory::new().with_declared_scalar_block(target.base.clone(), ty.byte_width(), ty),
    );
    let state = unowned
        .clone()
        .with_resource_context(ResourceContext::new().unchecked_with_fact(
            ResourceFact::own_memory(MemoryRange::access(target.clone(), ty)),
        ));
    let selected = state.program_point().for_exact_read();
    let read = KernelMemoryRead::at(selected.clone(), &source).written_read(kind);
    let root = KernelTerm::from_owned_machine_read(format, read.clone());
    let exports = KernelTermExport::machine_export_count();
    let store = |state: &ExecutionState, value: ExecutionValue| {
        let paths = write_program_lvalue_paths_for_initialization(
            state,
            LValue::memory_with_volatile(target.clone(), ty, false),
            value,
            ExecutionFacts::new(),
            Vec::new(),
            &PureFactContext::new(),
            &mut ExecutionBudget::for_new_execution(),
            false,
            Default::default(),
        )
        .unwrap();
        let [path]: [StatementExecutionPath; 1] = paths.try_into().unwrap();
        path
    };

    let refused = store(&unowned, root.clone().into());
    assert!(matches!(
        refused.outcome,
        StatementOutcome::RuntimeError(RuntimeError::MissingResource { .. })
    ));

    let path = store(&state, root.clone().into());
    let StatementOutcome::Normal(after) = path.outcome else {
        panic!("expected a successful ordinary store: {:?}", path.outcome);
    };
    let certificate = path
        .facts
        .fact_iter()
        .find_map(ExecutionPureFact::certified_store_data)
        .expect("checked store");
    let CertifiedStoreValue::RegisteredInt64Read(value) = &certificate.value else {
        panic!("the store certificate must own the retained signed producer");
    };
    assert_eq!(value.byte_width(), ty.byte_width());
    let (carrier, written) = value.exact_written_read().expect("checked stored read");
    assert_eq!(carrier, format);
    assert_eq!(written.identity(), read.identity());
    let (point, address, read_kind) = written.written_read_parts();
    assert!(point.written_read_key() == selected.written_read_key());
    assert_eq!((address, read_kind), (&source, kind));

    let version = after
        .program_point()
        .indexed_integer_version(&target, kind)
        .expect("version of the written cell");
    let stored = version
        .indexed_integer_store_value()
        .expect("recorded value");
    assert_eq!(stored, *value);
    let equation = certificate
        .value_equation
        .as_deref()
        .expect("store equation");
    let Proposition::ConditionIs(guard, true) = equation else {
        panic!("certified signed equality");
    };
    let KernelTermNode::BoolCompare {
        format: compared,
        relation,
        arguments: [_, right],
    } = guard.root().expect("stored equality root").node()
    else {
        panic!("expected the stored signed comparison");
    };
    assert_eq!((*compared, *relation), (format, CompareRelation::Equal));
    assert_eq!(right, &root);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_native_argument());
    // An owned Int64 read is its typed descriptor.
    assert!(matches!(
        root.integer_read_form(),
        Some(crate::kernel::IntegerReadForm::Descriptor { .. })
    ));
    assert!(!root.has_cached_machine_leaf());

    let literal = ProgramValue::int64_literal(-1);
    let control = store(&state, literal.clone().into());
    let certificate = control
        .facts
        .fact_iter()
        .find_map(ExecutionPureFact::certified_store_data)
        .expect("checked store for a legacy input");
    assert!(matches!(&certificate.value, CertifiedStoreValue::Native(value) if value == &literal));
}

/// End only the anonymous objects explicitly selected by this expression boundary.
fn end_aggregate_step_lifetimes(
    state: &ExecutionState,
    steps: &[u32],
) -> Result<ExecutionState, RuntimeError> {
    let mut next = stage_aggregate_step_lifetimes(state, steps)?;
    next.complete_staged_memory();
    Ok(next)
}

/// [`end_aggregate_step_lifetimes`] as steps of the atomic region in
/// progress, which completes them.
fn stage_aggregate_step_lifetimes(
    state: &ExecutionState,
    steps: &[u32],
) -> Result<ExecutionState, RuntimeError> {
    let mut next = state.clone();
    for step in steps {
        crate::instrumentation::record_deterministic_work(1);
        let Some(pointer) = next.aggregate_step_objects.get(step).cloned() else {
            continue;
        };
        next.aggregate_step_objects.remove(step);
        if let Some(error) = next.population_storage_retirement_refusal(&pointer.base) {
            return Err(error);
        }
        if let Some(error) = crate::kernel::mutexes::automatic_storage_refusal(
            &next,
            "aggregate expression result",
            &pointer.base,
        ) {
            return Err(error);
        }
        let Some(range) = next.memory().automatic_owner_range(&pointer) else {
            continue;
        };
        if let Some(error) = next.automatic_storage_borrow_refusal(&pointer.base) {
            return Err(error);
        }
        retire_automatic_storage_owner(
            &mut next,
            &"an aggregate expression result",
            &range,
            &PureFactContext::default(),
        )?;
        next.stage_memory(next.memory().without_local_block(&pointer.base));
        next.retire_population_storage(&pointer.base)?;
    }
    next.end_step_results(steps);
    Ok(next)
}

/// Materialize an aggregate step in typed anonymous storage, with no local binding.
fn execute_program_aggregate_step_paths(
    state: &ExecutionState,
    steps: &[u32],
    expression: &ProgramExpression,
    result_layout: &AggregateResultLayout,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let layout = &result_layout.layout;
    let pointer = Address::new(
        AddressBase::Temporary(budget.allocate_kernel_variable()?.0),
        AddressOffset::constant(0),
    );
    register_block_alignment(&pointer.base, layout.alignment_bytes());
    // The temporary's allocation, the copy into it, and its freezing are
    // the steps of this one region, installed together. The copy evaluates
    // its operand and reads at the point the region begins.
    let mut allocated = state.clone();
    allocated.stage_memory(allocated.memory().clone().with_classed_block(
        pointer.base.clone(),
        result_layout.declared_class.clone(),
        layout.size_bytes(),
    ));
    allocated.resources = allocated
        .resources
        .fork_with_equalities(assumptions)
        .unchecked_with_fact(ResourceFact::own_memory(MemoryRange::object(
            pointer.clone(),
            crate::kernel::LayoutSize::Bytes(layout.size_bytes()),
        )));
    let result = ProgramValue::typed_pointer(pointer.clone(), layout.address_type());
    let mut paths = execute_program_aggregate_copy_paths(
        state,
        &allocated,
        &ProgramExpression::value(result.clone()),
        expression,
        layout,
        AggregateCopyDestination::ResultTemporary,
        assumptions,
        budget,
    )?;
    for path in &mut paths {
        if let StatementOutcome::Normal(next) = &mut path.outcome {
            next.stage_memory(
                next.memory()
                    .clone()
                    .freeze_aggregate_result(&pointer.base, None),
            );
            for step in steps {
                next.set_retained_step_result(
                    *step,
                    ExecutionValue::from(result.clone()).retain_pointer_result(),
                );
                next.aggregate_step_objects.insert(*step, pointer.clone());
            }
        }
        complete_staged_path(path);
    }
    Ok(paths)
}

#[derive(Clone, Copy)]
enum AggregateCopyDestination {
    Assignment,
    ResultTemporary,
}

fn memory_region_write_obligation_outcome(
    state: &ExecutionState,
    pointer: &Address,
    bytes: impl Into<crate::kernel::LayoutSize>,
    destination: &MemoryRange,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
) -> Option<StatementOutcome> {
    #[cfg(any(test, feature = "test-support"))]
    let _fast =
        crate::kernel::search::FastOperationScope::enter("memory region write borrow check");
    let storage = storage_range(pointer, bytes.into());
    if let Some(error) = super::super::mutexes::storage_write_refusal(state, &storage, assumptions)
    {
        return Some(StatementOutcome::RuntimeError(error));
    }
    if let Some(outcome) = memory_write_ownership_outcome(state, storage, assumptions) {
        return Some(outcome);
    }
    require_write_borrow_separation(state, destination, obligations);
    None
}

/// The spans a copy of `layout` writes, each as its offset, its length and the
/// width of one element: its fields, its unions and, since the copy may change
/// it, its padding. For a layout of known size they cover the whole object.
fn aggregate_write_spans(layout: &AggregateLayout) -> impl Iterator<Item = (u32, u32, u32)> + '_ {
    let whole = |(offset, bytes)| (offset, bytes, bytes);
    layout
        .fields()
        .iter()
        .map(|field| {
            let ty = field.program_type();
            let element = ty.flat_array_parts().map_or(ty, |(element, _)| element);
            (field.offset_bytes(), ty.byte_width(), element.byte_width())
        })
        .chain(
            layout
                .unions()
                .iter()
                .map(|union| (union.offset_bytes(), union.size_bytes()))
                .map(whole),
        )
        .chain(
            crate::kernel::functions::padding_gaps(layout)
                .into_iter()
                .map(whole),
        )
}

/// What `refusal` reports for the first part of `span` that is not held, or
/// `None` when all of it is, in one piece or in several that meet between
/// elements. Halving asks about as many ranges as there are pieces, times the
/// logarithm of the length.
fn unheld_part<T>(
    (offset, bytes, element): (u32, u32, u32),
    refusal: &impl Fn(u32, u32) -> Option<T>,
) -> Option<T> {
    crate::instrumentation::record_deterministic_work(1);
    let refused = refusal(offset, bytes)?;
    let count = bytes.checked_div(element).unwrap_or(0);
    if count < 2 {
        return Some(refused);
    }
    let first = count / 2 * element;
    unheld_part((offset, first, element), refusal)
        .or_else(|| unheld_part((offset + first, bytes - first, element), refusal))
}

/// [`memory_region_write_obligation_outcome`] for a whole object of `layout`.
/// The object can be owned in pieces, as after a call took and returned one
/// field; the pieces must then own every span the copy writes.
fn aggregate_write_obligation_outcome(
    state: &ExecutionState,
    pointer: &Address,
    layout: &AggregateLayout,
    destination: &MemoryRange,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
) -> Option<StatementOutcome> {
    let storage = storage_range(pointer, layout.size());
    if let Some(error) = super::super::mutexes::storage_write_refusal(state, &storage, assumptions)
    {
        return Some(StatementOutcome::RuntimeError(error));
    }
    if let Some(whole) = memory_write_ownership_outcome(state, storage, assumptions) {
        // Without a known size the spans need not cover the object.
        if layout.size().bytes().is_none() {
            return Some(whole);
        }
        let refusal = |offset, bytes: u32| {
            let span = storage_range(&pointer.offset_by_bytes(offset), bytes.into());
            memory_write_ownership_outcome(state, span, assumptions)
        };
        let unowned = aggregate_write_spans(layout).find_map(|span| unheld_part(span, &refusal));
        if unowned.is_some() {
            return unowned;
        }
    }
    require_write_borrow_separation(state, destination, obligations);
    None
}

/// The object an aggregate copy's operand designates, or the outcome the copy
/// ends in when evaluating the operand designates none. Every operand path
/// yields one of the two: a dropped path would leave the others, and their
/// facts, standing for the whole statement.
fn aggregate_copy_operand(
    outcome: ExpressionOutcome<ExecutionValue>,
) -> Result<Pointer, StatementOutcome> {
    match outcome {
        ExpressionOutcome::Value(value) => match value.pointer() {
            Some(pointer) if pointer.is_null() => Err(StatementOutcome::UndefinedBehavior(
                UndefinedBehavior::InvalidMemory,
            )),
            Some(pointer) => Ok(pointer.clone()),
            None => Err(StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)),
        },
        ExpressionOutcome::UndefinedBehavior(error) => {
            Err(StatementOutcome::UndefinedBehavior(error))
        }
        ExpressionOutcome::RuntimeError(error) => Err(StatementOutcome::RuntimeError(error)),
    }
}

/// The object of `layout` at `address`, padding included, as the one element a
/// proof spells it as: `memory(*p)`.
fn whole_object_element(address: &Address, layout: &AggregateLayout) -> MemoryRange {
    match layout.size().bytes() {
        Some(size) => MemoryRange::from_bound_operands(
            address.clone(),
            0u32.into(),
            1u32.into(),
            size,
            crate::kernel::RangeIndexKind::Int32,
        ),
        None => MemoryRange::object(address.clone(), layout.size()),
    }
}

/// What an assignment `target = source` owes: C11 6.5.16.1p3 allows the two
/// objects to be the same or apart, not to overlap in part. `None` when that
/// already holds.
fn aggregate_copy_overlap_duty(
    state: &ExecutionState,
    target: &Pointer,
    source: &Pointer,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> Option<Proposition> {
    let (to, from) = (target.address(), source.address());
    if to == from || to.blocks_proven_distinct(from) {
        return None;
    }
    let written = whole_object_element(to, layout);
    // Storage that may be read but not written is held by a live view, and
    // the write already owes separation from every live view. That settles a
    // source whose every field is held so; one owned field is not enough.
    let viewed = |address: Address, bytes: u32| {
        crate::instrumentation::record_deterministic_work(1);
        state
            .resources()
            .memory_write_range(&address, bytes, assumptions)
            .is_none()
    };
    if is_external_memory_pointer(source)
        && state
            .borrow_ledger()
            .and_then(|ledger| ledger.memory_access_requirement(&written))
            .is_some()
        && layout.fields().iter().all(|field| {
            viewed(
                from.offset_by_layout(field.offset()),
                field.program_type().byte_width(),
            )
        })
        && layout.unions().iter().all(|union| {
            viewed(
                from.offset_by_bytes(union.offset_bytes()),
                union.size_bytes(),
            )
        })
    {
        return None;
    }
    let left = Resource::Memory(written);
    let right = Resource::Memory(whole_object_element(from, layout));
    let apart = layout.size().bytes().is_some_and(|size| {
        whole_objects_by_position(to, from, size, assumptions)
            || assumptions.proves_stated_byte_separation(to, size, from, size)
    }) || state.separates_held_members(assumptions, |resources| {
        assumptions.proves_held_resources_separate(resources, &left, &right)
    });
    (!apart).then(|| {
        Proposition::Or(
            Box::new(Proposition::condition_is(
                StoredConditionTerm::pointer_equal(target, source),
                true,
            )),
            Box::new(Proposition::ResourceSeparate {
                left: Box::new(left),
                right: Box::new(right),
            }),
        )
    })
}

/// Whether the `size` bytes at `to` and at `from` are the same or apart by
/// where they lie: subobjects of one object at a constant distance, or
/// elements of one array, or fields of such elements. Known pointer
/// equalities may relate the two addresses, numeric ones included, since only
/// the two objects' bytes are compared.
fn whole_objects_by_position(
    to: &Address,
    from: &Address,
    size: u32,
    assumptions: &PureFactContext,
) -> bool {
    let size = i64::from(size);
    let distance = |to: &Address, from: &Address| {
        assumptions
            .pointer_at_known_constant_base(to, from)
            .and_then(|aligned| aligned.offset_from_base(from)?.as_const())
    };
    if let Some(distance) = distance(to, from) {
        return distance == 0 || distance.unsigned_abs() >= size.unsigned_abs();
    }
    let (to, to_stride) = address_beside_strides(to, size);
    let (from, from_stride) = address_beside_strides(from, size);
    // The indexes move the distance by unknown multiples of `stride`.
    let stride = greatest_common_divisor(to_stride, from_stride);
    stride >= size.max(1)
        && distance(&to, &from).is_some_and(|distance| {
            let beside = distance.rem_euclid(stride);
            beside == 0 || (beside >= size && stride - beside >= size)
        })
}

/// `address` without its indexes scaled by `size` bytes or more, and the
/// greatest common divisor of their scales, 0 when there are none.
fn address_beside_strides(address: &Address, size: i64) -> (Address, i64) {
    let mut rest = AddressOffset::constant(0);
    let mut stride = 0;
    let mut pending = vec![&address.offset];
    while let Some(offset) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match offset.view() {
            OffsetView::Add(left, right) => pending.extend([right, left]),
            OffsetView::Int32Scaled { byte_width, .. }
            | OffsetView::Int64Scaled { byte_width, .. }
                if byte_width >= size.max(1) =>
            {
                stride = greatest_common_divisor(stride, byte_width);
            }
            _ => rest = AddressOffset::add(rest, offset.clone()),
        }
    }
    (address.with_offset(rest), stride)
}

fn greatest_common_divisor(mut left: i64, mut right: i64) -> i64 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

/// `before` is the state the atomic region the copy belongs to began in: the
/// copy evaluates its operands and reads there. `state` may have staged steps
/// of that region, so nothing is evaluated in it.
fn execute_program_aggregate_copy_paths(
    before: &ExecutionState,
    state: &ExecutionState,
    target: &ProgramExpression,
    source: &ProgramExpression,
    layout: &AggregateLayout,
    destination: AggregateCopyDestination,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let site = before.program_point();
    let mut paths = Vec::new();
    for target_path in evaluate_expression_value_paths(before, target, assumptions, budget)? {
        let ExecutionValuePath {
            outcome: target_outcome,
            facts: target_facts,
            obligations: target_obligations,
        } = target_path;
        let target_value = match aggregate_copy_operand(target_outcome) {
            Ok(value) => value,
            Err(refusal) => {
                paths.push(StatementExecutionPath::new(
                    refusal,
                    target_facts,
                    target_obligations,
                ));
                continue;
            }
        };
        let target_pointer = &target_value;
        let value_assumptions =
            assumptions_with_path_context(assumptions, &target_facts, &target_obligations);
        for source_path in
            evaluate_expression_value_paths(before, source, &value_assumptions, budget)?
        {
            let ExecutionValuePath {
                outcome: source_outcome,
                facts: source_facts,
                obligations: source_obligations,
            } = source_path;
            let Some((facts, mut obligations)) = merge_execution_pure_facts_and_obligations(
                &target_facts,
                &target_obligations,
                &source_facts,
                &source_obligations,
                assumptions,
            ) else {
                continue;
            };
            let source_value = match aggregate_copy_operand(source_outcome) {
                Ok(value) => value,
                Err(refusal) => {
                    paths.push(StatementExecutionPath::new(refusal, facts, obligations));
                    continue;
                }
            };
            let source_pointer = &source_value;
            let copy_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            // A copy writes only memory its writer owns now, so it is separated
            // by the current ownership, attached as a scalar store's is.
            let owner = current_store_owner(state, &copy_assumptions);
            let copy_assumptions = copy_assumptions.with_store_owner(owner);
            if let Some(refusal) = subobject_access_refusal(
                source_pointer.address(),
                source_pointer,
                layout.size().extent(),
                &facts,
                &obligations,
                &copy_assumptions,
            )
            .or_else(|| {
                subobject_access_refusal(
                    target_pointer.address(),
                    target_pointer,
                    layout.size().extent(),
                    &facts,
                    &obligations,
                    &copy_assumptions,
                )
            }) {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(refusal),
                    facts,
                    obligations,
                ));
                continue;
            }
            // C11 6.7.3p6: a write to an object defined `const` is undefined.
            if state
                .memory()
                .is_read_only_block(&target_pointer.address().base)
            {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
                    facts,
                    obligations,
                ));
                continue;
            }
            if let Some(resource) = missing_aggregate_copy_read_resource(
                state,
                source_pointer,
                layout,
                &copy_assumptions,
            ) {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                        resource: Box::new(resource),
                    }),
                    facts,
                    obligations,
                ));
                continue;
            }
            let write_refusal = match destination {
                AggregateCopyDestination::Assignment => {
                    // The byte slice covers the entire layout, including padding.
                    let byte_pointer = super::expression::cast_pointer_value(
                        target_pointer.clone(),
                        ProgramType::UInt8.ptr(),
                    );
                    let range = AllocationSize::of_layout(layout.size())
                        .local_storage_range(byte_pointer.address().clone())
                        .with_pointer_carrier(&byte_pointer);
                    aggregate_write_obligation_outcome(
                        state,
                        target_pointer.address(),
                        layout,
                        &range,
                        &copy_assumptions,
                        &mut obligations,
                    )
                }
                AggregateCopyDestination::ResultTemporary => memory_write_storage_outcome(
                    state,
                    target_pointer.address(),
                    layout.size(),
                    &copy_assumptions,
                ),
            };
            if let Some(outcome) = write_refusal {
                paths.push(StatementExecutionPath::new(outcome, facts, obligations));
                continue;
            }
            if let Some(resource) = missing_aggregate_copy_write_resource(
                state,
                target_pointer,
                layout,
                &copy_assumptions,
            ) {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                        resource: Box::new(resource),
                    }),
                    facts,
                    obligations,
                ));
                continue;
            }
            let bounds =
                aggregate_copy_bounds_duty(state, source_pointer, layout, false, &copy_assumptions)
                    .and_then(|read| {
                        let write = aggregate_copy_bounds_duty(
                            state,
                            target_pointer,
                            layout,
                            true,
                            &copy_assumptions,
                        )?;
                        Ok(read.into_iter().chain(write))
                    });
            match bounds {
                Ok(duties) => obligations.extend(duties.map(ProofObligation::new)),
                Err(refusal) => {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::UndefinedBehavior(refusal),
                        facts,
                        obligations,
                    ));
                    continue;
                }
            }
            if matches!(destination, AggregateCopyDestination::Assignment)
                && let Some(duty) = aggregate_copy_overlap_duty(
                    state,
                    target_pointer,
                    source_pointer,
                    layout,
                    &copy_assumptions,
                )
            {
                obligations.push(
                    ProofObligation::verification_condition(duty)
                        .with_context("struct assignment between partially overlapping objects"),
                );
            }
            let mut state = state.clone();
            let next_memory = match crate::kernel::functions::copy_aggregate_fields_checked_at(
                &state,
                &site,
                source_pointer.address(),
                target_pointer.address(),
                layout,
                &copy_assumptions,
            ) {
                Ok(memory) => memory,
                Err(undefined_behavior) => {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::UndefinedBehavior(undefined_behavior),
                        facts,
                        obligations,
                    ));
                    continue;
                }
            };
            // The copy is a step of the region in progress, which completes it.
            state.stage_memory(next_memory);
            // The object may be a scalar local reached through its address.
            refresh_scalar_local_after_memory_store(
                &mut state,
                target_pointer.address(),
                layout.size().extent(),
                &copy_assumptions,
            );
            if matches!(destination, AggregateCopyDestination::Assignment)
                && let Some(bytes) = layout.size().extent().bytes()
            {
                // Its reads are kept from the point the copy reaches.
                state.complete_staged_memory();
                state.note_kept_by_store(before, target_pointer.address().clone(), bytes);
                state = crate::kernel::functions::without_claims_an_assignment_ended(
                    state,
                    target_pointer.address(),
                    layout,
                    &copy_assumptions,
                );
            }
            paths.push(StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(state)),
                facts,
                obligations,
            ));
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// The composition of what the writer owns at `state`, if it has one to
/// state: the ownership a write at `state` is separated by.
pub(in crate::kernel) fn current_store_owner(
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<ResourceContext> {
    state
        .observable_facts_assuming_valid(assumptions)
        .into_iter()
        .find_map(|fact| match fact {
            Proposition::ResourceComposition(owner) => Some(owner),
            _ => None,
        })
}

/// What a copy of `layout` still owes for the bytes it reads or, for `write`,
/// stores at `pointer`: that all of them lie in the object there, as a field's
/// own access owes. Storage this function reaches without a resource has no
/// owned range to bound the copy, only its block. `Err` when a layout of
/// unknown size is not the whole of its block.
pub(in crate::kernel) fn aggregate_copy_bounds_duty(
    state: &ExecutionState,
    pointer: &Pointer,
    layout: &AggregateLayout,
    write: bool,
    assumptions: &PureFactContext,
) -> Result<Option<Proposition>, UndefinedBehavior> {
    let memory = state.memory();
    let logical = !write
        && assumptions.should_allow_symbolic_contract_loads()
        && !assumptions.should_require_owned_expression_loads();
    if logical
        || is_external_memory_pointer(pointer)
        || memory.access_extent_in_bounds(pointer, layout.size().extent())
    {
        return Ok(None);
    }
    let Some(bytes) = layout.size().bytes() else {
        let whole = pointer.offset.as_const() == Some(0)
            && memory.block_allocation_size(&pointer.base)
                == Some(&AllocationSize::of_layout(layout.size()));
        return if whole {
            Ok(None)
        } else {
            Err(UndefinedBehavior::InvalidMemory)
        };
    };
    let duty = if write {
        Proposition::MemoryCanStore {
            memory: memory.clone(),
            point: state.memory_point(),
            pointer: pointer.address().clone(),
            byte_width: bytes,
        }
    } else {
        Proposition::memory_loadable(
            memory,
            state.memory_point(),
            pointer.address().clone(),
            crate::kernel::StoredMachineTerm::from(bytes),
            false,
        )
    };
    Ok(
        (!assumptions.proves_exact(&duty) && !assumptions.proves_atomic_memory_or_resource(&duty))
            .then_some(duty),
    )
}

fn missing_aggregate_copy_write_resource(
    state: &ExecutionState,
    target: &Pointer,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> Option<ResourceFact> {
    if !is_external_memory_pointer(target)
        && target.bounds_are_known()
        && assumptions.provenance_equal(target.provenance(), &target.address().object_identity())
    {
        return None;
    }
    let refusal = |offset, bytes| {
        let pointer = target.offset_by_bytes(offset);
        let provenance = Some(target.access_provenance());
        let resources = state.resources();
        if resources
            .designated_memory_write_range(&pointer, provenance, bytes, assumptions)
            .is_some()
        {
            return None;
        }
        Some(ResourceFact::own_memory(MemoryRange::from_bound_operands(
            pointer,
            0u32.into(),
            1u32.into(),
            bytes,
            crate::kernel::RangeIndexKind::Int32,
        )))
    };
    aggregate_write_spans(layout).find_map(|span| unheld_part(span, &refusal))
}

pub(in crate::kernel) fn missing_aggregate_copy_read_resource(
    state: &ExecutionState,
    source: &Pointer,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> Option<ResourceFact> {
    // A modular by-value return creates fresh caller storage, just as a
    // body return materializes a local return object. Copying that value
    // does not borrow an external resource. Use the temporary's recorded
    // bounds, not merely its identity, to authorize this selected copy.
    if matches!(source.base, AddressBase::Temporary(_))
        && source.bounds_are_known()
        && assumptions.provenance_equal(source.provenance(), &source.address().object_identity())
        && match layout.size().bytes() {
            Some(bytes) => state.memory().access_in_bounds(source, bytes),
            // A generic struct's size is a term: the block must have been
            // created with that very size, and the copy start at its start.
            None => {
                source.offset.as_const() == Some(0)
                    && state.memory().block_allocation_size(&source.base)
                        == Some(&AllocationSize::of_layout(layout.size()))
            }
        }
    {
        return None;
    }
    if (!crate::kernel::eval::is_external_memory_pointer(source)
        && source.bounds_are_known()
        && assumptions.provenance_equal(source.provenance(), &source.address().object_identity())
        && !state.memory().requires_explicit_read_authority(source)
        && !assumptions.should_require_owned_expression_loads())
        || (assumptions.should_allow_symbolic_contract_loads()
            && !assumptions.should_require_owned_expression_loads())
    {
        return None;
    }
    for field in layout.fields() {
        crate::instrumentation::record_deterministic_work(1);
        // A field of abstract type is read as its whole object.
        if matches!(field.program_type(),
            ProgramType::Parameter(parameter) if parameter.has_abstract_size())
        {
            let access = MemoryRange::access(
                source.offset_by_layout(field.offset()),
                field.program_type(),
            );
            if !state
                .resources()
                .permits_object_access(&access, false, assumptions)
            {
                return Some(ResourceFact::view_memory(access));
            }
            continue;
        }
        let start = source.offset_by_layout(field.offset());
        let ty = field.program_type();
        let element = ty.flat_array_parts().map_or(ty, |(element, _)| element);
        let missing = unheld_part(
            (0, ty.byte_width(), element.byte_width()),
            &|offset, bytes| {
                let pointer = start.offset_by_bytes(offset);
                let provenance = Some(source.access_provenance());
                let resources = state.resources();
                if resources.permits_designated_memory_read(
                    &pointer,
                    provenance,
                    bytes,
                    assumptions,
                ) {
                    return None;
                }
                Some(ResourceFact::view_memory(MemoryRange::from_bound_operands(
                    pointer,
                    0u32.into(),
                    1u32.into(),
                    bytes,
                    crate::kernel::RangeIndexKind::Int32,
                )))
            },
        );
        if missing.is_some() {
            return missing;
        }
    }
    for union in layout.unions() {
        crate::instrumentation::record_deterministic_work(1);
        let pointer = source.offset_by_bytes(union.offset_bytes());
        if !state.resources().permits_designated_memory_read(
            &pointer,
            Some(source.access_provenance()),
            union.size_bytes(),
            assumptions,
        ) {
            return Some(ResourceFact::view_memory(MemoryRange::from_bound_operands(
                pointer,
                0u32.into(),
                1u32.into(),
                union.size_bytes(),
                crate::kernel::RangeIndexKind::Int32,
            )));
        }
    }
    None
}

#[derive(Clone, Copy)]
enum AllocationDestination<'a> {
    Local(&'a BindingName),
    Value(ProgramType),
}

impl AllocationDestination<'_> {
    fn program_type(self, state: &ExecutionState) -> Option<ProgramType> {
        match self {
            Self::Local(name) => state.local_object_type(name),
            Self::Value(program_type) => Some(program_type),
        }
    }

    fn finish(
        self,
        state: &ExecutionState,
        value: ProgramValue,
        assumptions: &PureFactContext,
        budget: &mut ExecutionBudget,
    ) -> ExecutionResult<Vec<StatementExecutionPath>> {
        match self {
            Self::Local(name) => execute_program_lvalue_assignment_paths(
                state,
                &crate::kernel::program_expression::variable(name),
                &ProgramExpression::value(value),
                assumptions,
                budget,
            ),
            Self::Value(_) => Ok(vec![
                StatementExecutionPath::new(
                    StatementOutcome::Normal(Box::new(state.clone())),
                    Vec::new().into(),
                    Vec::new(),
                )
                .with_call_result(Some(value)),
            ]),
        }
    }
}

pub(super) fn execute_program_heap_allocate_paths(
    state: &ExecutionState,
    target: &BindingName,
    bytes_expression: &ProgramExpression,
    zeroed: bool,
    object_type: Option<&(crate::kernel::effective_type::CAccessClass, u32, u32)>,
    ends_program_on_failure: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    execute_program_heap_allocate_to_paths(
        state,
        AllocationDestination::Local(target),
        bytes_expression,
        zeroed,
        object_type,
        ends_program_on_failure,
        assumptions,
        budget,
    )
}

fn heap_allocation_target(
    target: Option<ProgramType>,
    object_type: Option<&(crate::kernel::effective_type::CAccessClass, u32, u32)>,
) -> Result<(ProgramType, u32), Vec<StatementExecutionPath>> {
    let Some(target_type) = target.filter(|ty| ty.is_object_pointer()) else {
        return Err(vec![StatementExecutionPath::new(
            StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
            Vec::new().into(),
            Vec::new(),
        )]);
    };
    // The destination type alone never establishes a record extent.
    // Untyped allocations use byte ranges until a layout is available.
    let width = target_type
        .pointee_width()
        .or_else(|| {
            object_type
                .map(|(_, width, _)| *width)
                .filter(|width| *width != 0)
        })
        .unwrap_or(1);

    Ok((target_type, width))
}

fn execute_program_heap_allocate_to_paths(
    state: &ExecutionState,
    target: AllocationDestination<'_>,
    bytes_expression: &ProgramExpression,
    zeroed: bool,
    object_type: Option<&(crate::kernel::effective_type::CAccessClass, u32, u32)>,
    ends_program_on_failure: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let (target_type, element_width) =
        match heap_allocation_target(target.program_type(state), object_type) {
            Ok(target) => target,
            Err(paths) => return Ok(paths),
        };

    // calloc's size is its count of `count_width`-byte elements: the count
    // alone is evaluated, never the product (`design/heap-allocation-sizes.md`,
    // stage 4).
    let (element_count_expression, count_width) =
        match zeroed.then(|| calloc_operands(bytes_expression)).flatten() {
            Some((count, width)) => (Some(count), width),
            None => (
                heap_element_count_expression(bytes_expression, element_width),
                element_width,
            ),
        };
    let evaluated_size_expression = element_count_expression.unwrap_or(bytes_expression);
    let mut paths = Vec::new();
    for size_path in
        evaluate_expression_value_paths(state, evaluated_size_expression, assumptions, budget)?
    {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = size_path;
        let ExpressionOutcome::Value(value) = outcome else {
            let outcome = match outcome {
                ExpressionOutcome::UndefinedBehavior(error) => {
                    StatementOutcome::UndefinedBehavior(error)
                }
                ExpressionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                ExpressionOutcome::Value(_) => {
                    StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
                }
            };
            paths.push(StatementExecutionPath::new(outcome, facts, obligations));
            continue;
        };
        let effective_assumptions =
            assumptions_with_path_context(assumptions, &facts, &obligations);
        if let Some(root) = value.shared()
            && matches!(root.node(), KernelTermNode::Match(_))
            && let Some((format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32), word)) =
                value.machine()
            && let Some(refusal) = word_allocation_size_validity_refusal(
                word.into(),
                format == MachineIntegerType::UInt32,
                format == MachineIntegerType::UInt32,
                count_width,
                element_count_expression.is_some(),
                &effective_assumptions,
            )
        {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(refusal),
                facts,
                obligations,
            ));
            continue;
        }
        let size = match requested_allocation_input(value) {
            Ok(size) => size,
            Err(refusal) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(refusal),
                    facts,
                    obligations,
                ));
                continue;
            }
        };
        // calloc's `n * w` is not a `size_t` product (it returns null when
        // the product is not representable), so it is never evaluated as
        // one: its count must be decided `1 <= n <= PTRDIFF_MAX / w`, and a
        // 64-bit size calloc does not split into its operands is refused.
        let (bytes, size_refusal) = if zeroed
            && element_count_expression.is_none()
            && size.amount.kind() == AllocationSizeKind::UInt64
        {
            (
                size.into_allocation_size(),
                Some(RuntimeError::HeapAllocationSize),
            )
        } else if element_count_expression.is_some() {
            let refusal =
                allocation_size_validity_refusal(&size, count_width, true, &effective_assumptions);
            let wrapped = if zeroed {
                None
            } else {
                size.wrapped_product(count_width, &effective_assumptions)
            };
            match (refusal, wrapped) {
                // An inexact `size_t` product is the block `malloc`
                // allocates: its wrapped value, admitted as a raw byte count.
                (Some(_), Some(product)) => {
                    let refusal = allocation_size_validity_refusal(
                        &product,
                        1,
                        false,
                        &effective_assumptions,
                    );
                    (product.into_allocation_size(), refusal)
                }
                (refusal, _) => (size.scaled(count_width).into_allocation_size(), refusal),
            }
        } else {
            // Heap blocks are byte-addressed even when the receiving pointer
            // has a wider logical element type. Typed accesses still carry
            // their own width and must fit in the resulting byte size.
            let refusal = allocation_size_validity_refusal(&size, 1, false, &effective_assumptions);
            (size.into_allocation_size(), refusal)
        };
        if let Some(refusal) = size_refusal {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(refusal),
                facts,
                obligations,
            ));
            continue;
        }

        // An identity the heap already uses is skipped through the same
        // counter, so it is spent here rather than left for a later
        // allocation to hand to something else.
        let pointer = loop {
            let identity = budget.allocate_kernel_variable()?;
            if !state.memory().heap_identity_in_use(identity.0) {
                break Address::symbolic(identity);
            }
        };
        // A failure that ends the program leaves no execution to continue:
        // the one that does is the success, whose pointer is not null.
        let mut facts = facts;
        if ends_program_on_failure {
            add_internal_condition_path_fact(
                &mut facts,
                &effective_assumptions,
                pointer_is_null_condition(pointer.clone()),
                false,
            )
            .expect("a fresh allocation's success is consistent");
        }
        let object_class = object_type.and_then(|(class, size, alignment)| {
            (*alignment as u64 <= crate::kernel::primitives::HEAP_ALLOCATION_ALIGNMENT
                && effective_assumptions
                    .decide_boolean_operand(bytes.contains_at_least(*size).producer_view())
                    == Some(true))
            .then(|| class.clone())
        });
        // The allocation is a step of this region, which stores its result
        // next: the region's one install takes both.
        let mut success_state = state.clone();
        success_state.stage_memory(state.memory().clone().with_pending_typed_heap_allocation(
            pointer.clone(),
            bytes,
            zeroed,
            object_class.clone(),
        ));
        success_state.record_pending_population_storage_creation(pointer.base.clone());
        let assigned = target.finish(
            &success_state,
            ProgramValue::typed_pointer(pointer, target_type)
                .with_pointer_object_class(object_class),
            &effective_assumptions,
            budget,
        )?;
        for assigned_path in assigned {
            let Some((merged_facts, mut merged_obligations)) =
                merge_execution_pure_facts_and_obligations(
                    &facts,
                    &obligations,
                    &assigned_path.facts,
                    &assigned_path.obligations,
                    assumptions,
                )
            else {
                continue;
            };
            // Its success already known, the allocation is a live block now.
            let outcome = match assigned_path.outcome {
                StatementOutcome::Normal(state) if ends_program_on_failure => {
                    let mut state = resolve_pending_heap_allocations_recording(
                        &state,
                        &assumptions_with_path_context(
                            assumptions,
                            &merged_facts,
                            &merged_obligations,
                        ),
                        &mut merged_obligations,
                    );
                    state.complete_staged_memory();
                    StatementOutcome::Normal(Box::new(state))
                }
                StatementOutcome::Normal(mut state) => {
                    state.complete_staged_memory();
                    StatementOutcome::Normal(state)
                }
                outcome => outcome,
            };
            paths.push(
                StatementExecutionPath::new(outcome, merged_facts, merged_obligations)
                    .with_call_result(assigned_path.call_result),
            );
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn heap_allocation_element_width(state: &ExecutionState, base: &Address) -> u32 {
    state
        .locals
        .bindings
        .values()
        .find_map(|binding| {
            let LocalBinding::Object {
                value,
                program_type,
                ..
            } = binding
            else {
                return None;
            };
            let pointer = value.pointer()?;
            (pointer.address() == base)
                .then(|| program_type.pointee_width())
                .flatten()
        })
        .unwrap_or(1)
}

/// The owned range of a whole heap block. Use bytes when the size does
/// not spell a whole number of elements of the requested width.
fn heap_block_range(
    base: Address,
    size: &AllocationSize,
    requested_width: u32,
) -> (MemoryRange, u32) {
    match size.stored_element_count(requested_width) {
        Some(count) => (
            size.range_with_stored_count(base, count, requested_width),
            requested_width,
        ),
        None => (size.byte_range(base), ProgramType::UInt8.byte_width()),
    }
}

/// A live mutex may hold the missing bytes. Report it first, even when
/// consumption failed, and refuse retirement if it still occupies the block.
fn remaining_heap_resources(
    state: &ExecutionState,
    range: &MemoryRange,
    consumed: Option<ResourceContext>,
    complete_access: ResourceFact,
    assumptions: &PureFactContext,
) -> Result<ResourceContext, RuntimeError> {
    if let Some(error) =
        super::super::mutexes::storage_retirement_refusal(state, range, assumptions)
    {
        return Err(error);
    }
    consumed.ok_or_else(|| RuntimeError::MissingResource {
        resource: Box::new(complete_access),
    })
}

#[derive(Clone, Debug)]
struct RequestedAllocationSize {
    amount: AllocationSize,
    unsigned: bool,
    /// The size's type admits values above `INT32_MAX` (`uint32`), so the
    /// facts must bound it to the signed 32-bit allocation size.
    needs_size_bound: bool,
    /// The size is a `size_t` in C, so `size * w` for a `size_t` or `int`
    /// constant `w` is C's wrapping `size_t` product. A `long` times an
    /// `int` constant may instead overflow, which is undefined.
    wraps: bool,
}

impl RequestedAllocationSize {
    /// A 32-bit size of the given signedness.
    fn int32(term: KernelTerm, unsigned: bool, needs_size_bound: bool) -> Self {
        Self {
            amount: AllocationSize::from_stored(crate::kernel::StoredMachineTerm::new(
                MachineIntegerType::Int32,
                term,
            ))
            .expect("an int32 size"),
            unsigned,
            needs_size_bound,
            wraps: false,
        }
    }

    /// A symbolic 64-bit size as C's `size_t` argument: a `long` is read as
    /// its conversion, so a negative one is above `PTRDIFF_MAX`.
    fn uint64(term: KernelTerm, wraps: bool) -> Self {
        Self::wide(
            AllocationSize::from_stored(crate::kernel::StoredMachineTerm::new(
                MachineIntegerType::UInt64,
                term,
            ))
            .expect("a uint64 size"),
            wraps,
        )
    }

    fn wide(size: AllocationSize, wraps: bool) -> Self {
        debug_assert_eq!(size.kind(), AllocationSizeKind::UInt64);
        Self {
            amount: size,
            unsigned: true,
            needs_size_bound: false,
            wraps,
        }
    }

    /// The value C computes for `self * element_width` when the facts do not
    /// prove the product exact: the wrapped `size_t` product of a `size_t`
    /// count (`design/heap-allocation-sizes.md`, stage 2), a real block of that many
    /// bytes. `None` for a `long` count, whose product may be undefined.
    fn wrapped_product(&self, element_width: u32, assumptions: &PureFactContext) -> Option<Self> {
        (self.amount.kind() == AllocationSizeKind::UInt64 && self.wraps).then(|| {
            let product = self.scaled(element_width);
            match exact_unsigned_size_value(product.amount.byte_operand(), assumptions) {
                Some(value) => fixed_allocation_size(value, true),
                None => product,
            }
        })
    }

    /// The bytes of `self` elements of `element_width` bytes, in the size's
    /// format. The caller checks that the count fits when the allocation
    /// requires an exact product.
    fn scaled(&self, element_width: u32) -> Self {
        let size = self.amount.map_stored_bytes(|stored| {
            if self.amount.kind() == AllocationSizeKind::Int32 {
                let format = MachineIntegerType::Int32;
                let width = KernelTerm::machine_word(format, element_width.into());
                let root = KernelTerm::machine_multiply_folded32(
                    format,
                    [stored.operand_view(), MachineOperandView::Shared(&width)],
                );
                return StoredMachineTerm::from_root(root).expect("int32 allocation product");
            }
            if element_width == 1 {
                return stored.clone();
            }
            let width = u64::from(element_width);
            let operand = stored.operand_view();
            if let Some(bits) = (width == 0)
                .then_some(0)
                .or_else(|| operand.written_unsigned64_constant())
            {
                let root = KernelTerm::machine_word(
                    MachineIntegerType::UInt64,
                    bits.wrapping_mul(width).into(),
                );
                return StoredMachineTerm::from_root(root).expect("UInt64 product literal");
            }
            let bytes = if let Some((_, read)) = stored.exact_written_read() {
                KernelTerm::from_owned_machine_read(MachineIntegerType::UInt64, read.into_owned())
            } else {
                KernelTerm::written_machine_operand_view(MachineIntegerType::UInt64, operand)
            };
            let width = KernelTerm::machine_word(MachineIntegerType::UInt64, width.into());
            let root = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Multiply,
                [bytes, width],
            );
            StoredMachineTerm::from_root(root).expect("UInt64 allocation product")
        });
        Self {
            amount: size,
            unsigned: self.unsigned,
            needs_size_bound: false,
            wraps: self.wraps,
        }
    }

    fn into_allocation_size(self) -> AllocationSize {
        self.amount
    }

    /// The size as a constant byte count, in either format.
    fn constant_bytes(&self) -> Option<u64> {
        match self.amount.kind() {
            AllocationSizeKind::Int32 => self.amount.constant_bytes().map(u64::from),
            AllocationSizeKind::UInt64 => self.amount.byte_operand().written_unsigned64_constant(),
        }
    }

    /// `bytes <= self`, compared in the size's format and signedness.
    fn at_least(&self, bytes: u32) -> StoredConditionTerm {
        match (self.amount.kind(), self.unsigned) {
            (AllocationSizeKind::UInt64, _) => {
                uint64_size_at_least(self.amount.byte_operand(), u64::from(bytes))
            }
            (AllocationSizeKind::Int32, unsigned) => size_compare32(
                unsigned,
                CompareRelation::LessEqual,
                [
                    MachineOperandView::Shared(&super::operators::int32_literal(bytes)),
                    self.amount.byte_operand(),
                ],
            ),
        }
    }
}

/// `bytes <= size` for an admitted 64-bit allocation size. A size `n * k`
/// with a constant `k` is exact ([`uint64_allocation_size_bytes_are_exact`]), so
/// the comparison is `ceil(bytes / k) <= n` over its element count, which
/// the facts about `n` decide where the wrapping product would not.
fn uint64_size_at_least(size: MachineOperandView<'_>, bytes: u64) -> StoredConditionTerm {
    let (count, bound) = crate::kernel::reasoning::uint64_size_in_elements(size, bytes);
    let bound = KernelTerm::machine_word(MachineIntegerType::UInt64, bound.into());
    StoredConditionTerm::written_unsigned_word64_order_views(
        CompareRelation::LessEqual,
        MachineOperandView::Shared(&bound),
        count,
    )
}

/// The constant zeroed prefix of a reallocated block: the smaller of the old
/// zeroed bytes and the new size, when that is a constant. Both constant, it
/// is their minimum; one constant, it is that one where the facts decide it
/// is the smaller. A prefix that is not a 32-bit constant is not modeled.
fn realloc_zeroed_prefix(
    old_prefix: &AllocationSize,
    new_size: &RequestedAllocationSize,
    assumptions: &PureFactContext,
) -> Option<u32> {
    let old_constant = match old_prefix.kind() {
        AllocationSizeKind::Int32 => old_prefix.constant_bytes().map(u64::from),
        AllocationSizeKind::UInt64 => old_prefix.byte_operand().written_unsigned64_constant(),
    };
    let prefix = match (old_constant, new_size.constant_bytes()) {
        (Some(old), Some(new)) => old.min(new),
        (Some(old), None) => {
            let old = u32::try_from(old).ok()?;
            (assumptions.decide_boolean_operand(new_size.at_least(old).producer_view())
                == Some(true))
            .then_some(u64::from(old))?
        }
        (None, Some(new)) => {
            let new = u32::try_from(new).ok()?;
            let shrinks = match old_prefix.kind() {
                AllocationSizeKind::Int32 => size_compare32(
                    true,
                    CompareRelation::LessEqual,
                    [
                        MachineOperandView::Shared(&super::operators::int32_literal(new)),
                        old_prefix.byte_operand(),
                    ],
                ),
                AllocationSizeKind::UInt64 => {
                    uint64_size_at_least(old_prefix.byte_operand(), u64::from(new))
                }
            };
            (assumptions.decide_boolean_operand(shrinks.producer_view()) == Some(true))
                .then_some(u64::from(new))?
        }
        (None, None) => return None,
    };
    u32::try_from(prefix).ok()
}

/// Borrow a wide size at the evaluator boundary. Its written term determines
/// the stored width. Facts about a symbolic size check its validity.
fn requested_allocation_input(
    value: ExecutionValue,
) -> Result<RequestedAllocationSize, RuntimeError> {
    if value.shared().is_some()
        && let Some((format, operand)) = value.written_machine()
    {
        match format {
            MachineIntegerType::Int64 => {
                if let Some(size) = operand.int64_constant() {
                    return Ok(fixed_allocation_size(size as u64, false));
                }
            }
            MachineIntegerType::UInt64 => {
                if let Some(size) = operand.uint64_constant() {
                    return Ok(fixed_allocation_size(size, true));
                }
                if !value.is_pointer_integer()
                    && let MachineOperandView::Shared(root) = operand
                    && let Some(term) = crate::kernel::RetainedUInt64::from_exact_root(root)
                    && let Some(size) = AllocationSize::from_stored(term.into_stored())
                {
                    return Ok(RequestedAllocationSize::wide(size, true));
                }
            }
            MachineIntegerType::Int128 | MachineIntegerType::UInt128 => {
                return Err(RuntimeError::TypeMismatch);
            }
            _ => {}
        }
    }
    let value = value.into_native();
    let refusal = allocation_size_refusal(&value);
    allocation_size_value(value).ok_or(refusal)
}

/// The refusal for a size [`allocation_size_value`] does not accept, or
/// `realloc` does not resize to: a 64-bit size is named as such, not as a
/// type error.
fn allocation_size_refusal(value: &ProgramValue) -> RuntimeError {
    match value.numeric_value() {
        ProgramValue::Int64(_) | ProgramValue::UInt64(_) => RuntimeError::HeapAllocationSize,
        _ => RuntimeError::TypeMismatch,
    }
}

/// The allocation size a C allocation size makes (`design/heap-allocation-sizes.md`,
/// D1 and D2). A 32-bit or narrower size is a checked 32-bit size, and so
/// is an intrinsically constant 64-bit `size_t`/`long` size that fits
/// `uint32`. A symbolic 64-bit size keeps its value as C's
/// `size_t` argument (a `long` converted). A `uint32` size is admitted here
/// and must still be bounded by `INT32_MAX`, and a 64-bit one by
/// `PTRDIFF_MAX` ([`allocation_size_validity_refusal`]).
fn allocation_size_value(value: ProgramValue) -> Option<RequestedAllocationSize> {
    match value.numeric_value().clone() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Bool(term) => Some(RequestedAllocationSize::int32(
            KernelTerm::boolean_cast(MachineIntegerType::Int32, term.truth()),
            true,
            false,
        )),
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)) => {
            let (_, word) = value.written_integer_operand()?;
            Some(RequestedAllocationSize::int32(
                KernelTerm::written_machine_operand_view(MachineIntegerType::Int32, word),
                false,
                false,
            ))
        }
        ProgramValue::Int32(term) => Some(RequestedAllocationSize::int32(
            term.operand_root().clone(),
            false,
            false,
        )),
        ProgramValue::UInt32(term) => Some(RequestedAllocationSize::int32(
            KernelTerm::written_machine_operand_view(
                MachineIntegerType::Int32,
                term.operand_view(),
            ),
            true,
            true,
        )),
        ProgramValue::Int64(term) => Some(
            match MachineOperandView::Shared(term.operand_root()).int64_constant() {
                Some(value) => fixed_allocation_size(value as u64, false),
                None => RequestedAllocationSize::uint64(
                    KernelTerm::machine_cast_folded(
                        crate::kernel::MachineCastSpelling::UInt64FromInt64,
                        MachineIntegerType::Int64,
                        MachineIntegerType::UInt64,
                        MachineOperandView::Shared(term.operand_root()),
                    ),
                    false,
                ),
            },
        ),
        ProgramValue::UInt64(term) => Some(
            match MachineOperandView::Shared(term.operand_root()).uint64_constant() {
                Some(bits) => fixed_allocation_size(bits, true),
                None => RequestedAllocationSize::wide(
                    AllocationSize::from_stored(term.into_stored())?,
                    true,
                ),
            },
        ),
        ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)
        | ProgramValue::Void
        | ProgramValue::Pointer(_)
        | ProgramValue::Parameter(_)
        | ProgramValue::Float32(_)
        | ProgramValue::Float64(_) => None,
    }
}

fn fixed_allocation_size(value: u64, wraps: bool) -> RequestedAllocationSize {
    match u32::try_from(value) {
        Ok(value) => {
            RequestedAllocationSize::int32(super::operators::int32_literal(value), false, false)
        }
        Err(_) => RequestedAllocationSize::uint64(super::operators::uint64_literal(value), wraps),
    }
}

/// `left relation right` over a 32-bit size, at `uint32` or `int32`.
fn size_compare32(
    unsigned: bool,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> StoredConditionTerm {
    let format = if unsigned {
        MachineIntegerType::UInt32
    } else {
        MachineIntegerType::Int32
    };
    StoredConditionTerm::word32_compare_views(format, relation, operands)
}

/// `calloc(n, w)`'s count `n` and constant element size `w`: the C front end
/// lowers the call to `n * w` with `w` the target's element or struct size.
fn calloc_operands(bytes_expression: &ProgramExpression) -> Option<(&ProgramExpression, u32)> {
    let ProgramExpression::Multiply(count, width) = bytes_expression else {
        return None;
    };
    let ProgramExpression::Value(width) = width.as_ref() else {
        return None;
    };
    let (format, word) = width.value().written_machine()?;
    let width = match format {
        MachineIntegerType::Int32 => word.word32_constant()?,
        MachineIntegerType::UInt64 => u32::try_from(word.uint64_constant()?).ok()?,
        _ => return None,
    };
    (width > 0).then_some((count.as_ref(), width))
}

fn heap_element_count_expression(
    bytes_expression: &ProgramExpression,
    element_width: u32,
) -> Option<&ProgramExpression> {
    let is_element_width_expression = |expression: &ProgramExpression| {
        expression == &ProgramExpression::value(int32(element_width))
            || expression
                == &crate::kernel::program_expression::uint64_literal(u64::from(element_width))
    };
    match bytes_expression {
        ProgramExpression::Multiply(left, right) if is_element_width_expression(right) => {
            Some(left.as_ref())
        }
        ProgramExpression::Multiply(left, right) if is_element_width_expression(left) => {
            Some(right.as_ref())
        }
        _ => None,
    }
}

fn exact_unsigned_size_value(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> Option<u64> {
    if let Some(value) = term.uint64_constant() {
        return Some(value);
    }
    if let Some(value) = crate::kernel::assumptions::exact_signed_constant_view(term, assumptions) {
        return u64::try_from(value).ok();
    }
    let (MachineIntegerType::UInt64, op, [left, right]) = term.binary()? else {
        return None;
    };
    let apply = match op {
        MachineBinaryOp::Add => u64::wrapping_add,
        MachineBinaryOp::Subtract => u64::wrapping_sub,
        MachineBinaryOp::Multiply => u64::wrapping_mul,
        _ => return None,
    };
    Some(apply(
        exact_unsigned_size_value(left, assumptions)?,
        exact_unsigned_size_value(right, assumptions)?,
    ))
}

/// Whether the facts decide that a 64-bit size is exact: an element count
/// `1 <= n <= PTRDIFF_MAX / element_width` (so `n * element_width` does not
/// wrap), or a byte count `1 <= bytes <= PTRDIFF_MAX` whose top-level
/// product, if it is one, is by a constant `k` with the other factor at most
/// `PTRDIFF_MAX / k` (`design/heap-allocation-sizes.md`, D3).
///
/// The product condition is what lets a reader take `n * k` bytes as `n`
/// elements ([`crate::kernel::reasoning::uint64_element_count_from_bytes`]):
/// a `size_t` product may wrap without undefined behavior, and its wrapped
/// value bounded by `PTRDIFF_MAX` says nothing about `n`. A product of two
/// symbolic factors is not admitted.
fn uint64_allocation_size_is_exact(
    size: &RequestedAllocationSize,
    element_width: u32,
    element_count: bool,
    assumptions: &PureFactContext,
) -> bool {
    let holds = |condition: StoredConditionTerm| {
        assumptions.decide_boolean_operand(condition.producer_view()) == Some(true)
    };
    let term = size.amount.byte_operand();
    if element_count {
        let width = u64::from(element_width.max(1));
        let zero = KernelTerm::machine_word(MachineIntegerType::UInt64, 0);
        let bound = KernelTerm::machine_word(
            MachineIntegerType::UInt64,
            u128::from(i64::MAX as u64 / width),
        );
        return holds(StoredConditionTerm::written_unsigned_word64_order_views(
            CompareRelation::GreaterThan,
            term,
            MachineOperandView::Shared(&zero),
        )) && holds(StoredConditionTerm::written_unsigned_word64_order_views(
            CompareRelation::LessEqual,
            term,
            MachineOperandView::Shared(&bound),
        ));
    }
    uint64_allocation_size_bytes_are_exact(term, assumptions)
}

/// Whether `bytes`, a `uint64` byte count, is a 64-bit allocation size: positive
/// and at most `PTRDIFF_MAX`, and, when it is a top-level product with a
/// constant factor `k`, with its other factor decided at most
/// `PTRDIFF_MAX / k`, so the product is exact and reads back as its elements
/// ([`crate::kernel::reasoning::uint64_element_count_from_bytes`]). A product
/// of two symbolic factors is not one. `malloc` and a contract's
/// `allocation(p, bytes)` admit a 64-bit size only under this decision.
pub(in crate::kernel) fn uint64_allocation_size_bytes_are_exact(
    bytes: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let holds = |condition: StoredConditionTerm| {
        assumptions.decide_boolean_operand(condition.producer_view()) == Some(true)
    };
    let at_most = |term: MachineOperandView<'_>, width: u64| {
        let bound = super::operators::uint64_literal(i64::MAX as u64 / width);
        holds(StoredConditionTerm::unsigned_word64_order_views(
            crate::kernel::CompareRelation::LessEqual,
            term,
            MachineOperandView::Shared(&bound),
        ))
    };
    let positive = |term: MachineOperandView<'_>| {
        let zero = super::operators::uint64_literal(0);
        holds(StoredConditionTerm::unsigned_word64_order_views(
            crate::kernel::CompareRelation::GreaterThan,
            term,
            MachineOperandView::Shared(&zero),
        ))
    };
    // A symbolic layout's size: an object type's size is at most
    // `PTRDIFF_MAX`, and it is positive when a field takes known bytes.
    if let Some((layout, None)) = crate::kernel::SymbolicLayoutName::of_operand(bytes) {
        return layout.size_is_positive();
    }
    // An abstract type's size, `sizeof(T)`: every type's size is at most
    // `isize::MAX`, `PTRDIFF_MAX`, which the term carries; it may be 0, so
    // positivity is the facts' (`design/abstract-types.md`, section 1).
    if crate::kernel::TypeParameterName::of_size_operand(bytes).is_some() {
        return positive(bytes);
    }
    match bytes.binary() {
        // `1 <= n <= PTRDIFF_MAX / k` makes `n * k` exact, so it is also
        // positive and at most `PTRDIFF_MAX`.
        Some((
            MachineIntegerType::UInt64,
            crate::kernel::MachineBinaryOp::Multiply,
            [left, right],
        )) => match (left.uint64_constant(), right.uint64_constant()) {
            (_, Some(width)) if width > 0 => positive(left) && at_most(left, width),
            (Some(width), _) if width > 0 => positive(right) && at_most(right, width),
            _ => false,
        },
        _ => positive(bytes) && at_most(bytes, 1),
    }
}

/// Why an admitted allocation size cannot be a heap block's size, if it cannot. An
/// element count must be positive and fit with `element_width`; a raw byte
/// count must be positive and, for a `uint32`, at most `INT32_MAX`; a 64-bit
/// size must be exact and at most `PTRDIFF_MAX` bytes
/// ([`uint64_allocation_size_is_exact`]).
fn allocation_size_validity_refusal(
    size: &RequestedAllocationSize,
    element_width: u32,
    element_count: bool,
    assumptions: &PureFactContext,
) -> Option<RuntimeError> {
    if size.amount.kind() == AllocationSizeKind::UInt64 {
        return (!uint64_allocation_size_is_exact(size, element_width, element_count, assumptions))
            .then_some(RuntimeError::HeapAllocationSize);
    }
    word_allocation_size_validity_refusal(
        size.amount.byte_operand(),
        size.unsigned,
        size.needs_size_bound,
        element_width,
        element_count,
        assumptions,
    )
}

fn word_allocation_size_validity_refusal(
    term: MachineOperandView<'_>,
    unsigned: bool,
    needs_size_bound: bool,
    element_width: u32,
    element_count: bool,
    assumptions: &PureFactContext,
) -> Option<RuntimeError> {
    let format = if unsigned {
        MachineIntegerType::UInt32
    } else {
        MachineIntegerType::Int32
    };
    let holds = |relation, bound| {
        let bound = super::operators::int32_literal(bound);
        let check = StoredConditionTerm::machine_compare_views(
            format,
            relation,
            [term, MachineOperandView::Shared(&bound)],
        );
        assumptions.decide_boolean_operand(check.producer_view()) == Some(true)
    };
    if !holds(CompareRelation::GreaterThan, 0) {
        return Some(RuntimeError::TypeMismatch);
    }
    // Block tokens store a word size as Int32. A count must fit after
    // multiplication by its element width, even if the input was unsigned.
    if (element_count || needs_size_bound)
        && !holds(CompareRelation::LessEqual, i32::MAX as u32 / element_width)
    {
        return Some(if needs_size_bound {
            RuntimeError::HeapAllocationSizeAboveInt32
        } else {
            RuntimeError::TypeMismatch
        });
    }
    None
}

fn heap_pointer_argument(value: &ExecutionValue, null_type: ProgramType) -> Option<Pointer> {
    if let Some(pointer) = value.pointer() {
        return Some(pointer.clone());
    }
    let (MachineIntegerType::Int32, operand) = value.machine()? else {
        return None;
    };
    let operand = MachineOperandView::Shared(operand);
    if operand.word_call().is_some() {
        return None;
    }
    let bits = operand
        .written_word32()
        .or_else(|| operand.word32_constant());
    (bits == Some(0)).then(|| Pointer::new(Address::null(), null_type))
}

/// A C allocator whose call execution implements itself, where the program
/// has no function of its name. `malloc` and `calloc` assigned to a local are
/// `HeapAllocate` instead.
#[derive(Clone, Copy)]
pub(in crate::kernel) enum ModeledAllocator {
    Malloc,
    Calloc,
    Realloc,
}

impl ModeledAllocator {
    pub(in crate::kernel) fn named(name: &str) -> Option<Self> {
        match name {
            "malloc" => Some(Self::Malloc),
            "calloc" => Some(Self::Calloc),
            "realloc" => Some(Self::Realloc),
            _ => None,
        }
    }
}

fn execute_program_allocation_result_paths(
    state: &ExecutionState,
    result_type: Option<ProgramType>,
    allocator: ModeledAllocator,
    arguments: &[ProgramExpression],
    object_type: Option<&(crate::kernel::effective_type::CAccessClass, u32, u32)>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let refused = |error| {
        Ok(vec![StatementExecutionPath::new(
            StatementOutcome::RuntimeError(error),
            Vec::new().into(),
            Vec::new(),
        )])
    };
    let zeroed = matches!(allocator, ModeledAllocator::Calloc);
    let product;
    let bytes = match arguments {
        [bytes] if !zeroed => bytes,
        [count, width] if zeroed => {
            product = ProgramExpression::Multiply(Box::new(count.clone()), Box::new(width.clone()));
            &product
        }
        _ => {
            return refused(RuntimeError::WrongArity {
                expected: if zeroed { 2 } else { 1 },
                actual: arguments.len(),
            });
        }
    };
    let Some(result_type) = result_type else {
        return refused(RuntimeError::TypeMismatch);
    };
    execute_program_heap_allocate_to_paths(
        state,
        AllocationDestination::Value(result_type),
        bytes,
        zeroed,
        object_type,
        false,
        assumptions,
        budget,
    )
}

fn execute_program_realloc_result_paths(
    state: &ExecutionState,
    result_type: Option<ProgramType>,
    arguments: &[ProgramExpression],
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let [old_expression, size_expression] = arguments else {
        return Ok(vec![StatementExecutionPath::new(
            StatementOutcome::RuntimeError(RuntimeError::WrongArity {
                expected: 2,
                actual: arguments.len(),
            }),
            Vec::new().into(),
            Vec::new(),
        )]);
    };
    let (target_type, element_width) = match heap_allocation_target(result_type, None) {
        Ok(target) => target,
        Err(paths) => return Ok(paths),
    };
    let element_count_expression = heap_element_count_expression(size_expression, element_width);

    let mut paths = Vec::new();
    for old_path in evaluate_expression_value_paths(state, old_expression, assumptions, budget)? {
        let ExecutionValuePath {
            outcome,
            facts,
            obligations,
        } = old_path;
        let ExpressionOutcome::Value(old_value) = outcome else {
            let outcome = match outcome {
                ExpressionOutcome::UndefinedBehavior(error) => {
                    StatementOutcome::UndefinedBehavior(error)
                }
                ExpressionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                ExpressionOutcome::Value(_) => unreachable!(),
            };
            paths.push(StatementExecutionPath::new(outcome, facts, obligations));
            continue;
        };

        let effective_assumptions =
            assumptions_with_path_context(assumptions, &facts, &obligations);
        let Some(old_argument) = heap_pointer_argument(&old_value, target_type) else {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts,
                obligations,
            ));
            continue;
        };

        let old_pointer = old_argument.address().clone();
        // C specifies realloc(NULL, size) as an allocation. Reuse the
        // existing pending-allocation machinery so a later null check can
        // resolve this branch just like malloc/calloc.
        if old_pointer == Address::null() {
            for allocation_path in execute_program_heap_allocate_to_paths(
                state,
                AllocationDestination::Value(target_type),
                size_expression,
                false,
                None,
                false,
                &effective_assumptions,
                budget,
            )? {
                let Some((merged_facts, merged_obligations)) =
                    merge_execution_pure_facts_and_obligations(
                        &facts,
                        &obligations,
                        &allocation_path.facts,
                        &allocation_path.obligations,
                        assumptions,
                    )
                else {
                    continue;
                };
                paths.push(
                    StatementExecutionPath::new(
                        allocation_path.outcome,
                        merged_facts,
                        merged_obligations,
                    )
                    .with_call_result(allocation_path.call_result),
                );
            }
            continue;
        }

        let released = releasable_heap_allocation(state, &old_argument, &effective_assumptions);
        let (old_pointer, claimed_memory, old_bytes) = match released {
            Ok((pointer, memory, bytes)) => (pointer.address().clone(), memory, bytes),
            Err(error) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    facts,
                    obligations,
                ));
                continue;
            }
        };
        let (old_complete_range, old_range_width) =
            heap_block_range(old_pointer.clone(), &old_bytes, element_width);
        let old_allocation_range = old_bytes.byte_range(old_pointer.clone());
        for new_size_path in evaluate_expression_value_paths(
            state,
            element_count_expression.unwrap_or(size_expression),
            &effective_assumptions,
            budget,
        )? {
            let ExpressionPath {
                outcome: new_size_outcome,
                facts: size_facts,
                obligations: size_obligations,
            } = new_size_path;
            let ExpressionOutcome::Value(new_size_value) = new_size_outcome else {
                let outcome = match new_size_outcome {
                    ExpressionOutcome::UndefinedBehavior(error) => {
                        StatementOutcome::UndefinedBehavior(error)
                    }
                    ExpressionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                    ExpressionOutcome::Value(_) => {
                        StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
                    }
                };
                let Some((merged_facts, merged_obligations)) =
                    merge_execution_pure_facts_and_obligations(
                        &facts,
                        &obligations,
                        &size_facts,
                        &size_obligations,
                        assumptions,
                    )
                else {
                    continue;
                };
                paths.push(StatementExecutionPath::new(
                    outcome,
                    merged_facts,
                    merged_obligations,
                ));
                continue;
            };
            let size_assumptions = assumptions_with_path_context(
                &effective_assumptions,
                &size_facts,
                &size_obligations,
            );
            let size = match requested_allocation_input(new_size_value) {
                Ok(size) => size,
                Err(refusal) => {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(refusal),
                        size_facts,
                        size_obligations,
                    ));
                    continue;
                }
            };
            let new_bytes = if element_count_expression.is_some() {
                if let Some(refusal) =
                    allocation_size_validity_refusal(&size, element_width, true, &size_assumptions)
                {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(refusal),
                        size_facts,
                        size_obligations,
                    ));
                    continue;
                }
                size.scaled(element_width)
            } else {
                size
            };
            let all_facts = merge_facts(&facts, &size_facts, assumptions);
            let Some(all_facts) = all_facts else {
                continue;
            };
            let Some(all_obligations) =
                merge_obligations(&obligations, &size_obligations, &effective_assumptions)
            else {
                continue;
            };
            let effective_assumptions =
                assumptions_with_path_context(assumptions, &all_facts, &all_obligations);
            if let Some(refusal) =
                allocation_size_validity_refusal(&new_bytes, 1, false, &effective_assumptions)
            {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(refusal),
                    all_facts,
                    all_obligations,
                ));
                continue;
            }
            // The bytes that stay zero: the whole old block of a calloc, or
            // the constant prefix an earlier realloc kept, in its format.
            let zeroed_source = if state
                .memory()
                .heap
                .zeroed_allocations
                .contains(&old_pointer)
            {
                Some(old_bytes.clone())
            } else {
                state
                    .memory()
                    .heap
                    .zeroed_prefix_allocations
                    .get(&old_pointer)
                    .map(|&prefix| AllocationSize::int32(prefix))
            };
            let mut zeroed_prefix = match zeroed_source {
                None => None,
                Some(old_prefix) => {
                    let Some(prefix) =
                        realloc_zeroed_prefix(&old_prefix, &new_bytes, &effective_assumptions)
                    else {
                        paths.push(StatementExecutionPath::new(
                            StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                            all_facts,
                            all_obligations,
                        ));
                        continue;
                    };
                    Some(prefix)
                }
            };

            let allocation = ResourceFact::own_heap_allocation(old_pointer.clone(), &old_bytes);
            let Some(resources) = state
                .resources
                .clone()
                .without_fact_incrementally(&allocation, &effective_assumptions)
            else {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                        resource: Box::new(allocation),
                    }),
                    all_facts,
                    all_obligations,
                ));
                continue;
            };
            let complete_access = ResourceFact::own_memory(old_complete_range.clone());
            let consumed =
                resources.without_fact_incrementally(&complete_access, &effective_assumptions);
            let resources = match remaining_heap_resources(
                state,
                &old_allocation_range,
                consumed,
                complete_access,
                &effective_assumptions,
            ) {
                Ok(resources) => resources,
                Err(error) => {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(error),
                        all_facts,
                        all_obligations,
                    ));
                    continue;
                }
            };
            if let Some(error) = heap_retirement_refusal(
                state,
                &resources,
                &old_pointer,
                &old_bytes,
                old_range_width,
                &effective_assumptions,
            ) {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    all_facts,
                    all_obligations,
                ));
                continue;
            }

            let old_cells = state
                .memory()
                .clone()
                .cells
                .logical()
                .iter()
                .filter(|(pointer, _)| pointer.base == old_pointer.base)
                .map(|(pointer, value)| (pointer.offset.clone(), value.clone()))
                .collect::<Vec<_>>();
            let mut copied_cells = Vec::new();
            let mut copy_is_unsupported = false;
            for (offset, value) in old_cells {
                // A block the function received starts where its pointer does,
                // not at offset 0 of the base its address is written from.
                let Some(offset) = crate::kernel::SymbolicLayoutName::constant_displacement(
                    Some(&old_pointer.offset),
                    &offset,
                ) else {
                    // Not copied, a value only becomes unknown. It may have
                    // replaced any of calloc's zeros, though.
                    if zeroed_prefix.is_some() {
                        copy_is_unsupported = true;
                        break;
                    }
                    continue;
                };
                let Some(end) = offset.checked_add(value.byte_width()) else {
                    zeroed_prefix = zeroed_prefix.map(|prefix| prefix.min(offset));
                    continue;
                };
                // Such a base also holds the cells of other objects.
                let holds = |size: StoredConditionTerm| {
                    effective_assumptions.decide_boolean_operand(size.producer_view()) == Some(true)
                };
                let in_old_block = match old_bytes.kind() {
                    AllocationSizeKind::UInt64 => {
                        uint64_size_at_least(old_bytes.byte_operand(), u64::from(end))
                    }
                    AllocationSizeKind::Int32 => old_bytes.contains_at_least(end),
                };
                if holds(new_bytes.at_least(end)) && holds(in_old_block) {
                    copied_cells.push((offset, value));
                } else {
                    // The initialized cell reaches into the truncated tail, or
                    // may, and is intentionally not copied. Its leading bytes
                    // can still lie in the new block, holding what was stored
                    // there, so calloc's zeros end where the cell starts.
                    zeroed_prefix = zeroed_prefix.map(|prefix| prefix.min(offset));
                }
            }
            // The old block's initialized bytes the new allocation holds,
            // whether or not a cell above carries their value: each run cut
            // at the new size where that is a constant, and kept whole where
            // the facts place its end inside the new size. A run the facts
            // cannot place is left out, which can only refuse a later read.
            let mut initialized_prefix = Vec::new();
            let starts_its_base = old_pointer.offset.as_const() == Some(0);
            let runs = starts_its_base
                .then(|| state.memory().initialized_runs_in_block(&old_pointer.base))
                .into_iter()
                .flatten();
            for (start, length) in runs {
                let end = start + i64::from(length);
                let Ok(end_constant) = u32::try_from(end) else {
                    continue;
                };
                if effective_assumptions
                    .decide_boolean_operand(new_bytes.at_least(end_constant).producer_view())
                    == Some(true)
                {
                    initialized_prefix.push((start, length));
                } else if let Some(new_size) = new_bytes
                    .constant_bytes()
                    .and_then(|new_size| i64::try_from(new_size).ok())
                    && new_size > start
                    && start >= 0
                {
                    let kept =
                        u32::try_from(new_size - start).map_or(length, |kept| kept.min(length));
                    initialized_prefix.push((start, kept));
                }
            }
            if copy_is_unsupported {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    all_facts,
                    all_obligations,
                ));
                continue;
            }

            let pending_pointer = loop {
                let identity = budget.allocate_kernel_variable()?;
                if !state.memory().heap_identity_in_use(identity.0) {
                    break Address::symbolic(identity);
                }
            };
            // Save the call-entry borrow footprint. Only success retires the
            // old allocation, and intervening proof steps can change the ledger.
            let retirement_separation = state.borrow_ledger().and_then(|ledger| {
                let byte_pointer = super::expression::cast_pointer_value(
                    old_argument.clone(),
                    ProgramType::UInt8.ptr(),
                );
                let range = old_allocation_range
                    .clone()
                    .with_pointer_carrier(&byte_pointer);
                ledger
                    .memory_access_requirement(&range)
                    .map(std::sync::Arc::new)
            });
            let pending_memory = claimed_memory
                .clone()
                .with_pending_heap_allocation(
                    pending_pointer.clone(),
                    new_bytes.clone().into_allocation_size(),
                    false,
                )
                .with_pending_heap_reallocation(
                    pending_pointer.clone(),
                    PendingReallocation {
                        old_pointer: old_pointer.clone(),
                        old_bytes: old_bytes.clone(),
                        zeroed_prefix,
                        copied_cells: copied_cells
                            .into_iter()
                            .map(|(offset, value)| {
                                (AddressOffset::constant(i64::from(offset)), value)
                            })
                            .collect(),
                        initialized_prefix,
                        retirement_separation,
                    },
                );
            // The old block may already be gone, so nothing may use it until the
            // result is compared with null. A null result gives it back.
            let mut pending_state = state.clone().with_memory(pending_memory);
            pending_state.resources = resources;
            // A failed resize keeps the block but not the record that this
            // function created it, which can only refuse a later claim.
            if let Err(error) = pending_state.retire_population_storage(&old_pointer.base) {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    all_facts,
                    all_obligations,
                ));
                continue;
            }
            let assigned = AllocationDestination::Value(target_type).finish(
                &pending_state,
                ProgramValue::typed_pointer(pending_pointer, target_type),
                &effective_assumptions,
                budget,
            )?;
            for assigned_path in assigned {
                let Some((merged_facts, merged_obligations)) =
                    merge_execution_pure_facts_and_obligations(
                        &all_facts,
                        &all_obligations,
                        &assigned_path.facts,
                        &assigned_path.obligations,
                        assumptions,
                    )
                else {
                    continue;
                };
                paths.push(
                    StatementExecutionPath::new(
                        assigned_path.outcome,
                        merged_facts,
                        merged_obligations,
                    )
                    .with_call_result(assigned_path.call_result),
                );
            }
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// The live block a `free` or `realloc` of `argument` releases: the pointer
/// under the name the block is live by, the memory with the block's claim
/// registered, and its size. A block the function received is live by the
/// `allocation` token it owns.
fn releasable_heap_allocation(
    state: &ExecutionState,
    argument: &Pointer,
    assumptions: &PureFactContext,
) -> Result<(Pointer, SymbolicMemory, AllocationSize), RuntimeError> {
    // Resolve the allocation's owned base through the same argument
    // equality used to consume its token. A proven alias names that
    // allocation; it must not create a second lifetime under the alias.
    // The query's byte count is a placeholder: candidates match by base.
    let allocation_query =
        ResourceFact::own_designated_allocation(argument.clone(), &AllocationSize::int32(0));
    let declared_allocation = state
        .resources
        .direct_match_candidates_for(&allocation_query, assumptions)
        .into_iter()
        .filter_map(ResourceFact::allocation_size)
        .find(|(base, _)| {
            crate::kernel::resource_arguments_proven_equal(
                &ProgramValue::Pointer((*base).clone()).into(),
                &ProgramValue::Pointer(argument.clone()).into(),
                assumptions,
            )
        });
    let (mut pointer, declared_allocation) = match declared_allocation {
        Some((base, bytes)) => (base.clone().with_type(argument.program_type()), Some(bytes)),
        None => (argument.clone(), None),
    };
    // The owned token can itself be spelled by a returned alias. Resolve
    // that address to its indexed storage coordinate before asking whether
    // it is the exact live allocation base. Keep provenance and bounds;
    // this address spelling grants no permission and preserves offsets.
    // A call may have ended the allocation under that name and a later one
    // returned the block, which is then live under the returned name only.
    let memory = state.memory();
    let storage = assumptions
        .equality_graph
        .storage_address(pointer.address());
    if memory.live_heap_block_size(&storage).is_some()
        || memory.live_heap_block_size(pointer.address()).is_none()
    {
        pointer.replace_pointer(storage);
    }
    if memory.is_in_reallocating_block(pointer.address()) {
        return Err(RuntimeError::UnresolvedAllocationOutcome);
    }
    if let Some(bytes) = memory.releasable_heap_block_size(pointer.address()) {
        let bytes = bytes.clone();
        return Ok((pointer, memory.clone(), bytes));
    }
    if memory.is_deallocated_heap_address(pointer.address(), assumptions) {
        return Err(RuntimeError::InvalidFree(InvalidFree::DoubleFree));
    }
    if memory.is_live_heap_address(pointer.address(), assumptions) {
        // The base of a block live under another of its names is not inside
        // it: what is missing is the right to free it.
        return Err(assumptions
            .exact_pointer_aliases(pointer.address())
            .find_map(|alias| memory.live_heap_block_size(alias))
            .map_or(
                RuntimeError::InvalidFree(InvalidFree::InteriorPointer),
                |bytes| RuntimeError::MissingResource {
                    resource: Box::new(ResourceFact::own_designated_allocation(
                        argument.clone(),
                        bytes,
                    )),
                },
            ));
    }
    // A zero-byte token names no block, so there is none to free.
    let claimed = declared_allocation
        .filter(|bytes| bytes.constant_bytes() != Some(0))
        .and_then(|bytes| {
            let memory = memory
                .clone()
                .with_heap_allocation_claim(pointer.address().clone(), bytes.clone())?;
            Some((memory, bytes))
        });
    match claimed {
        Some((memory, bytes)) => Ok((pointer, memory, bytes)),
        None => Err(RuntimeError::InvalidFree(InvalidFree::NonHeapPointer)),
    }
}

fn execute_program_heap_free_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let mut paths = Vec::new();
    for path in evaluate_expression_value_paths(state, expression, assumptions, budget)? {
        let ExecutionValuePath {
            outcome,
            mut facts,
            mut obligations,
        } = path;
        let outcome =
            outcome.map_value(|value| heap_pointer_argument(&value, ProgramType::Void.ptr()));
        let ExpressionOutcome::Value(Some(pointer)) = outcome else {
            let outcome = match outcome {
                ExpressionOutcome::UndefinedBehavior(error) => {
                    StatementOutcome::UndefinedBehavior(error)
                }
                ExpressionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                ExpressionOutcome::Value(_) => {
                    StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
                }
            };
            paths.push(StatementExecutionPath::new(outcome, facts, obligations));
            continue;
        };

        let effective_assumptions =
            assumptions_with_path_context(assumptions, &facts, &obligations);
        if pointer.is_null()
            || effective_assumptions.decide_boolean_operand(
                pointer_is_null_condition(pointer.address().clone()).producer_view(),
            ) == Some(true)
        {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(state.clone())),
                facts,
                obligations,
            ));
            continue;
        }

        // Retain the argument's spelling for the proof at this program point.
        let argument = pointer.clone();

        let released = releasable_heap_allocation(state, &pointer, &effective_assumptions);
        let (pointer, working_memory, bytes) = match released {
            Ok(released) => released,
            Err(error) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    facts,
                    obligations,
                ));
                continue;
            }
        };
        let element_width = pointer.program_type().pointee_width().unwrap_or(1);
        if let Some(error) = state.population_storage_retirement_refusal(&pointer.base) {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(error),
                facts,
                obligations,
            ));
            continue;
        }
        let full_allocation_range = bytes.byte_range(pointer.address().clone());
        let allocation = ResourceFact::own_designated_allocation(pointer.clone(), &bytes);
        let Some(resources) = state
            .resources
            .clone()
            .without_fact_delaying_normalization(&allocation, &effective_assumptions)
        else {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                    resource: Box::new(allocation),
                }),
                facts,
                obligations,
            ));
            continue;
        };
        // Free checks the remaining byte owner after consuming the token.
        // Keep its aliases in this branch, including a pointer returned
        // by a call under a different name from the allocation base.
        resources.publish_memory_changes_from(&state.resources, &effective_assumptions);
        let (complete_range, range_width) =
            heap_block_range(pointer.address().clone(), &bytes, element_width);
        let complete_access = ResourceFact::own_memory(complete_range);
        // Single-supplier consumption keeps unrelated holdings untouched.
        // Split and supported owners still need their composition checked.
        let consumed = resources
            .clone()
            .without_fact_delaying_normalization(&complete_access, &effective_assumptions)
            .or_else(|| {
                resources
                    .clone()
                    .without_fact_incrementally(&complete_access, &effective_assumptions)
            })
            .or_else(|| {
                resources
                    .normalized(&effective_assumptions)
                    .without_fact_delaying_normalization(&complete_access, &effective_assumptions)
            });
        let resources = match remaining_heap_resources(
            state,
            &full_allocation_range,
            consumed,
            complete_access,
            &effective_assumptions,
        ) {
            Ok(resources) => resources,
            Err(error) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(error),
                    facts,
                    obligations,
                ));
                continue;
            }
        };
        if let Some(ledger) = state.borrow_ledger() {
            // Check the full allocation at the argument's address, which was
            // resolved to its live base above. Keep the Surface byte carrier
            // so the separation can be stated at the free's entry.
            let byte_pointer =
                super::expression::cast_pointer_value(argument, ProgramType::UInt8.ptr());
            let range = bytes
                .byte_range(byte_pointer.address().clone())
                .with_pointer_carrier(&byte_pointer);
            if let Some(requirement) = ledger.memory_access_requirement(&range) {
                obligations.push(ProofObligation::verification_condition(requirement));
            }
        }
        if let Some(error) = heap_retirement_refusal(
            state,
            &resources,
            pointer.address(),
            &bytes,
            range_width,
            &effective_assumptions,
        ) {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(error),
                facts,
                obligations,
            ));
            continue;
        }
        let earlier_names = names_before_kept_calls(pointer.address(), &effective_assumptions);
        let (memory, pointer_frames) = working_memory
            .free_heap_block_and_owned_pointer_frames(
                pointer.address(),
                &effective_assumptions,
                &resources,
                earlier_names,
            )
            .expect("validated live heap base should free");
        // The freed memory is the next state; its reads are made at its point.
        let mut next = state
            .clone()
            .with_memory(memory.clone())
            .with_resource_context(resources);
        let after_point = next.program_point();
        next.note_kept_since(state, &next.resources().clone());
        for (address, value_type) in pointer_frames {
            let point = state.program_point();
            let before = if let Some(version) = point.indexed_typed_version(&address, value_type) {
                Pointer::from_point_read(version, value_type, &address)
            } else {
                let ProgramValue::Pointer(read) =
                    point.symbolic_pointer_version_load(&address, value_type)
                else {
                    unreachable!("a pointer version read has pointer type");
                };
                read
            };
            let ProgramValue::Pointer(after) =
                after_point.symbolic_pointer_version_load(&address, value_type)
            else {
                unreachable!("a pointer version read has pointer type");
            };
            if before != after {
                facts.push(ExecutionPureFact::certified(Proposition::condition_is(
                    StoredConditionTerm::reduced_pointer_equal(&before, &after),
                    true,
                )));
            }
        }
        if let Err(error) = next.retire_population_storage(&pointer.base) {
            paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(error),
                facts,
                obligations,
            ));
            continue;
        }
        paths.push(StatementExecutionPath::new(
            StatementOutcome::Normal(Box::new(next)),
            facts,
            obligations,
        ));
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn rebase_allocation_locals(state: &mut ExecutionState, base: &Address, resolved_base: &Address) {
    // Snapshot the indexed names before insert_binding moves them to the new address.
    let Some(names) = state.locals.pointer_objects_by_address.get(base).cloned() else {
        return;
    };
    for (name, ()) in names.iter() {
        let mut binding = state
            .locals
            .bindings
            .get(name)
            .expect("indexed pointer binding")
            .clone();
        let LocalBinding::Object { value, .. } = &mut binding else {
            unreachable!("only pointer objects are indexed by address")
        };
        let pointer = value.pointer().expect("indexed pointer value");
        *value =
            ProgramValue::Pointer(rebase_resolved_allocation(pointer, base, resolved_base)).into();
        state.locals.insert_binding(name.clone(), binding);
    }
}

/// Resolve one path, letting its caller record or discharge any retirement
/// prerequisites before the corresponding old allocation is retired.
/// Resolves `state`'s pending heap allocations whose success `assumptions`
/// decide, as steps staged in the atomic region in progress
/// ([`ExecutionState::stage_memory`]); the region completes them.
pub(crate) fn resolve_pending_heap_allocations_with<E>(
    state: &ExecutionState,
    assumptions: &PureFactContext,
    mut require: impl FnMut(ProofObligation) -> Result<(), E>,
) -> Result<ExecutionState, E> {
    let pending = state
        .memory()
        .heap
        .pending_allocations
        .keys()
        .cloned()
        .collect::<Vec<_>>();
    let mut state = state.clone();
    for base in pending {
        let Some(is_null) = assumptions
            .decide_boolean_operand(pointer_is_null_condition(base.clone()).producer_view())
        else {
            continue;
        };
        // Resolution rewrites the local pointer binding from the pending
        // base to the fresh live base. Capture its logical pointee width
        // before that rewrite so pointer-array and struct-array resources
        // retain their established coordinate system.
        let element_width = heap_allocation_element_width(&state, &base);
        let cells = state.memory().pending_allocation_cells(&base);
        if let Some(pending_reallocation) = state
            .memory()
            .heap
            .pending_reallocations
            .get(&base)
            .cloned()
        {
            if !is_null && let Some(separation) = &pending_reallocation.retirement_separation {
                require(ProofObligation::verification_condition(
                    separation.as_ref().clone(),
                ))?;
            }
            let (memory, bytes, resolved_base, _) = state
                .memory()
                .clone()
                .resolve_pending_heap_reallocation(&base, !is_null, assumptions, state.resources())
                .expect("collected pending reallocation should still exist");
            state.stage_memory(
                memory.with_resolved_allocation_cells(&cells, &base, |held| {
                    rebase_resolved_allocation(held, &base, &resolved_base)
                }),
            );
            rebase_allocation_locals(&mut state, &base, &resolved_base);
            // The call took the old block's resources: a successful resize
            // retired it, and a failed one gives it back unchanged.
            let (held, held_bytes) = if is_null {
                (
                    pending_reallocation.old_pointer,
                    pending_reallocation.old_bytes,
                )
            } else {
                (resolved_base, bytes)
            };
            state.resources = state
                .resources
                .unchecked_with_fact(ResourceFact::own_heap_allocation(held.clone(), &held_bytes))
                .unchecked_with_fact(ResourceFact::own_memory(
                    heap_block_range(held, &held_bytes, element_width).0,
                ));
            continue;
        }
        let (memory, bytes, resolved_base) = state
            .memory()
            .clone()
            .resolve_pending_heap_allocation(&base, !is_null)
            .expect("collected pending allocation should still exist");
        state.stage_memory(
            memory.with_resolved_allocation_cells(&cells, &base, |held| {
                rebase_resolved_allocation(held, &base, &resolved_base)
            }),
        );
        state.resolve_pending_population_storage_creation(
            &base.base,
            (!is_null).then(|| resolved_base.base.clone()),
        );
        rebase_allocation_locals(&mut state, &base, &resolved_base);
        if !is_null {
            state.resources = state
                .resources
                .unchecked_with_fact(ResourceFact::own_heap_allocation(
                    resolved_base.clone(),
                    &bytes,
                ))
                .unchecked_with_fact(ResourceFact::own_memory(
                    heap_block_range(resolved_base, &bytes, element_width).0,
                ));
        }
    }
    Ok(state)
}

fn resolve_pending_heap_allocations_recording(
    state: &ExecutionState,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
) -> ExecutionState {
    match resolve_pending_heap_allocations_with(state, assumptions, |obligation| {
        obligations.push(obligation);
        Ok::<_, std::convert::Infallible>(())
    }) {
        Ok(state) => state,
        Err(never) => match never {},
    }
}

#[cfg(test)]
pub(crate) fn resolve_pending_heap_allocations(
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> ExecutionState {
    let mut state = resolve_pending_heap_allocations_with(state, assumptions, |obligation| {
        assumptions
            .states_required_goal(obligation.proposition())
            .then_some(())
            .ok_or(obligation)
    })
    .expect("test requires checked allocation retirement");
    state.complete_staged_memory();
    state
}

fn has_live_thread_completion(state: &ExecutionState) -> bool {
    state.pending_thread_create.is_some()
        || state
            .thread_ledger
            .as_ref()
            .is_some_and(|ledger| ledger.has_live_workers())
}

fn live_thread_return_refusal() -> StatementOutcome {
    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
        "a function cannot return with a live pthread completion right".to_string(),
    ))
}

fn has_live_mutex(state: &ExecutionState) -> bool {
    state
        .opaque_mutex_acquisitions
        .as_ref()
        .is_some_and(|held| held.has_local_hold(state.borrow_participant))
        && !super::super::mutexes::guard_transfers::permits_return(state)
        || (!state.preserves_mutex_protocols
            && state
                .mutex_ledger
                .as_ref()
                .is_some_and(super::super::mutexes::MutexLedger::has_return_obligation))
}

fn live_mutex_return_refusal() -> StatementOutcome {
    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
        "a function cannot return with a held mutex or an unpublished guarded resource; unlock or destroy it first".to_string(),
    ))
}

/// The same authority obligations apply to explicit returns and void fallthrough.
pub(in crate::kernel) fn return_authority_refusal(
    state: &ExecutionState,
) -> Option<StatementOutcome> {
    if let Some(reason) = state
        .thread_ledger
        .as_ref()
        .and_then(|ledger| ledger.exit_refusal())
    {
        Some(StatementOutcome::RuntimeError(
            RuntimeError::FunctionContract(reason.into()),
        ))
    } else if has_live_thread_completion(state) {
        Some(live_thread_return_refusal())
    } else if has_live_mutex(state) {
        Some(live_mutex_return_refusal())
    } else {
        None
    }
}

/// What a `return` of the address of the function's own local, or of a local
/// whose block has already ended, leaves the caller: a pointer to an ended
/// object, of which nothing else is known. GCC returns null for it, while
/// other copies of the address keep their value, so it is not the local's
/// address (C11 6.2.4p2).
fn own_local_address_return(
    state: &ExecutionState,
    value: StoredExecutionValue,
) -> (StoredExecutionValue, ExecutionState) {
    let mut state = state.clone();
    let Some(pointer) = value.pointer() else {
        return (value, state);
    };
    if state.returns_record
        || !pointer.program_type().is_thin_pointer()
        || !pointer.address().base.is_local_block()
        || !(state.locals().has_slot_in_block(&pointer.address().base)
            || state.memory().is_ended_local_block(&pointer.address().base))
    {
        return (value, state);
    }
    // The generation counter only grows along a path, through joins and calls,
    // so no two of these addresses share a variable.
    let lifetime = state.next_local_lifetime();
    assert!(
        lifetime != u64::MAX,
        "ran out of automatic-object generations"
    );
    state = state.with_next_local_lifetime(lifetime + 1);
    let block = Variable::produced(Producer::EndedLocalAddress, lifetime);
    let mut memory = state.memory().clone();
    memory.end_unknown_local(AddressBase::Symbolic(block));
    state.set_memory(memory);
    let returned =
        ProgramValue::typed_pointer(Address::symbolic(block), pointer.program_type()).into();
    (returned, state)
}

/// Whether a `return` hands back a pointer the facts equate with one into the
/// function's own local, or into one that has ended. GCC may return null for it
/// as in [`own_local_address_return`], so the equality the facts state does not
/// hold of the result. A pointer the caller passed in is the caller's, whatever
/// address it has. Facts only refuse here; the value stays as written.
fn returns_known_own_local(
    state: &ExecutionState,
    value: &ExecutionValue,
    facts: &ExecutionFacts,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> bool {
    let Some(pointer) = value
        .pointer()
        .filter(|pointer| pointer.program_type().is_thin_pointer() && !state.returns_record)
    else {
        return false;
    };
    let address = pointer.address();
    let assumptions = assumptions_with_path_context(assumptions, facts, obligations);
    let graph = &assumptions.equality_graph;
    let mut place = graph.storage_address(address);
    if place.base == address.base
        && let Some(open) = graph.open_place(address)
    {
        place = graph.storage_address(&open);
    }
    let block = &place.base;
    *block != address.base
        && block.is_local_block()
        && (state.locals().has_slot_in_block(block) || state.memory().is_ended_local_block(block))
        && assumptions
            .pointer_in_block(address, &AddressBase::ExternalArgument)
            .is_none()
}

fn execute_program_return_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let mut paths = Vec::new();
    for expression_path in evaluate_expression_value_paths(state, expression, assumptions, budget)?
    {
        let ExecutionValuePath {
            outcome,
            facts,
            obligations,
        } = expression_path;
        match outcome {
            ExpressionOutcome::Value(value)
                if value.pointer().is_some_and(|pointer| {
                    state
                        .memory()
                        .heap
                        .pending_allocations
                        .contains_key(pointer)
                }) =>
            {
                let pointer = value.pointer().expect("pending pointer result").clone();
                for mut truthiness_path in pending_allocation_outcome_paths(
                    pointer.address().clone(),
                    facts,
                    obligations,
                    assumptions,
                ) {
                    let path_assumptions = assumptions_with_path_context(
                        assumptions,
                        &truthiness_path.facts,
                        &truthiness_path.obligations,
                    );
                    let resolved_state = resolve_pending_heap_allocations_recording(
                        state,
                        &path_assumptions,
                        &mut truthiness_path.obligations,
                    );
                    let resolved_pointer = if truthiness_path.is_true {
                        let AddressBase::Symbolic(variable) = pointer.base else {
                            unreachable!("pending malloc results have symbolic heap identities");
                        };
                        Address::new(AddressBase::Heap(variable.0), AddressOffset::constant(0))
                    } else {
                        Address::null()
                    };
                    let outcome = if let Some(refusal) = return_authority_refusal(&resolved_state) {
                        refusal
                    } else if resolved_state.memory().has_pending_heap_allocation() {
                        StatementOutcome::RuntimeError(RuntimeError::UnresolvedAllocationOutcome)
                    } else {
                        StatementOutcome::Return {
                            value: ProgramValue::typed_pointer(
                                resolved_pointer,
                                pointer.program_type(),
                            )
                            .with_pointer_object_type_evidence(
                                pointer.object_type_evidence().cloned(),
                            )
                            .into(),
                            state: Box::new(resolved_state),
                        }
                    };
                    paths.push(StatementExecutionPath::new(
                        outcome,
                        truthiness_path.facts,
                        truthiness_path.obligations,
                    ));
                }
            }
            ExpressionOutcome::Value(value) => {
                let outcome = if let Some(refusal) = return_authority_refusal(state) {
                    refusal
                } else if state
                    .thread_ledger
                    .as_ref()
                    .is_some_and(|ledger| !ledger.returns_launch_status(&value, assumptions))
                {
                    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                        "a launch must return the status of the declared invocation".into(),
                    ))
                } else if state.memory().has_pending_heap_allocation() {
                    StatementOutcome::RuntimeError(RuntimeError::UnresolvedAllocationOutcome)
                } else if returns_known_own_local(state, &value, &facts, &obligations, assumptions)
                {
                    StatementOutcome::UndefinedBehavior(UndefinedBehavior::EndedLocalPointerUse)
                } else {
                    let (value, state) = own_local_address_return(state, value.into());
                    StatementOutcome::Return {
                        value,
                        state: Box::new(state),
                    }
                };
                paths.push(StatementExecutionPath::new(outcome, facts, obligations));
            }
            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(undefined_behavior),
                    facts,
                    obligations,
                ));
            }
            ExpressionOutcome::RuntimeError(error) => paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(error),
                facts,
                obligations,
            )),
        }
    }
    Ok(paths)
}

fn pending_allocation_outcome_paths(
    pointer: Address,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    let is_null = pointer_is_null_condition(pointer);
    match decide_stored_with_facts(assumptions, &facts, &is_null) {
        Some(true) => vec![TruthinessPath {
            is_true: false,
            facts,
            obligations,
        }],
        Some(false) => vec![TruthinessPath {
            is_true: true,
            facts,
            obligations,
        }],
        None => {
            // The pending symbolic pointer is an internal representation of
            // malloc's nondeterministic outcome. Unlike a C `if` condition,
            // this split does not expose a new source-level assumption: each
            // resolved return outcome is valid without making the temporary
            // symbolic identity part of the execution theorem.
            let mut success_facts = facts.clone();
            add_internal_condition_path_fact(
                &mut success_facts,
                assumptions,
                is_null.clone(),
                false,
            )
            .expect("unknown malloc success fact should be consistent");

            let mut failure_facts = facts;
            add_internal_condition_path_fact(&mut failure_facts, assumptions, is_null, true)
                .expect("unknown malloc failure fact should be consistent");

            vec![
                TruthinessPath {
                    is_true: true,
                    facts: success_facts,
                    obligations: obligations.clone(),
                },
                TruthinessPath {
                    is_true: false,
                    facts: failure_facts,
                    obligations,
                },
            ]
        }
    }
}

/// The automatic objects one scope declares for itself.
///
/// C lowers a source block to a `Seq` tree, and the kernel has no statement
/// that stands for the block itself, so a scope's own declarations are the
/// ones reachable from its root through that tree. The walk stops at a nested
/// scope — an `if` arm, a loop body, a `switch` body — because control leaving
/// that scope retires what it declared, and stops at every other statement
/// because no other statement declares.
///
/// Bounded by the scope's own spine: the `Seq` nodes above its declarations,
/// which a source block has one of per statement it holds.
fn collect_scope_declared_names(statement: &ProgramStatement, names: &mut Vec<BindingName>) {
    match statement {
        ProgramStatement::Declare { name, .. } | ProgramStatement::DeclareAggregate { name, .. } => {
            names.push(name.binding().clone());
        }
        ProgramStatement::DeclareStatic { names: declared } => names.extend(declared.iter().cloned()),
        ProgramStatement::Seq(statements) => {
            for statement in statements.iter() {
                collect_scope_declared_names(statement, names);
            }
        }
        // Nested scopes retire their own declarations.
        ProgramStatement::If { .. }
        | ProgramStatement::Loop { .. }
        | ProgramStatement::Switch { .. }
        | ProgramStatement::TryCatchInt32 { .. }
        | ProgramStatement::UnwindCleanup { .. }
        // Everything else declares nothing.
        | ProgramStatement::ThrowOpaque(_)
        | ProgramStatement::CreateClosure { .. }
        | ProgramStatement::BuiltinConstantP { .. }
        | ProgramStatement::Skip
        | ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::EndAutomaticLifetimes { .. }
        | ProgramStatement::CopyAggregate { .. }
        | ProgramStatement::InitializeScalarArray { .. }
        | ProgramStatement::Assign { .. }
        | ProgramStatement::CallConstruct { .. }
        | ProgramStatement::Call { .. }
        | ProgramStatement::CallResult { .. }
        | ProgramStatement::HeapAllocate { .. }
        | ProgramStatement::HeapFree { .. }
        | ProgramStatement::AssertSeparate { .. }
        | ProgramStatement::Assert { .. }
        | ProgramStatement::StepValue { .. }
        | ProgramStatement::LoopTest { .. }
        | ProgramStatement::Return(_)
        | ProgramStatement::Throw(_)
        | ProgramStatement::Store { .. }
        | ProgramStatement::TypedStore { .. }
        | ProgramStatement::Update { .. } => {}
    }
}

/// The names a scope declares, in the order it declares them.
pub(in crate::kernel) fn scope_declared_names(statement: &ProgramStatement) -> Vec<BindingName> {
    let mut names = Vec::new();
    collect_scope_declared_names(statement, &mut names);
    names
}

/// Ends the automatic lifetimes of the objects a scope declared.
///
/// An automatic object's lifetime ends when control leaves the block that
/// declared it, however it leaves — falling off the end, `break`, `continue`,
/// `return`, `goto`, or a thrown outcome. Its storage stops existing, so a
/// pointer into it designates no object and a load through one is undefined
/// behaviour rather than a way to read what the block wrote.
///
/// The name is unbound as well as the storage retired, because the frame no
/// longer holds an object of that name: a later declaration of it is a
/// declaration, not a re-entry, and the mint gives it an identity of its own.
///
/// Bounded by the declarations of the exiting scope; it reads no other local
/// and no other block.
pub(in crate::kernel) fn end_scope_automatic_lifetimes(
    state: &ExecutionState,
    declared: &[BindingName],
    assumptions: &PureFactContext,
) -> Result<ExecutionState, RuntimeError> {
    let mut ended = stage_scope_automatic_lifetimes(state, declared, assumptions)?;
    ended.complete_staged_memory();
    // Only storage the scope owns raw is given up.
    ended.continue_held_since(state);
    Ok(ended)
}

/// [`end_scope_automatic_lifetimes`] as a step of the atomic region in
/// progress, which completes it.
fn stage_scope_automatic_lifetimes(
    state: &ExecutionState,
    declared: &[BindingName],
    assumptions: &PureFactContext,
) -> Result<ExecutionState, RuntimeError> {
    let mut state = state.clone();
    let mut memory = state.memory().clone();
    let mut retired = false;
    for name in declared {
        crate::instrumentation::record_deterministic_work(1);
        // A static object outlives the scope; only its name ends with it.
        if matches!(name, BindingName::Static(_)) {
            state.locals.unindex_source_binding(name);
            continue;
        }
        let Some(slot) = state.locals.slot(name).cloned() else {
            continue;
        };
        if slot.base.is_local_block() && memory.has_block(&slot.base) {
            if slot.base.prepared_argument_binding().is_some()
                && let Some(resource) = state.resources.prepared_argument_resource_name(&slot.base)
            {
                return Err(RuntimeError::FunctionContract(format!(
                    "C++ by-value argument still holds `{resource}` at the end of the full expression"
                )));
            }
            if let Some(error) = state.population_storage_retirement_refusal(&slot.base) {
                return Err(error);
            }
            if let Some(error) =
                super::super::mutexes::automatic_storage_refusal(&state, name, &slot.base)
            {
                return Err(error);
            }
            let range = memory
                .automatic_owner_range(&slot)
                .expect("live local block");
            if let Some(error) = state.automatic_storage_borrow_refusal(&slot.base) {
                return Err(error);
            }
            retire_automatic_storage_owner(&mut state, name, &range, assumptions)?;
            memory = memory.without_local_block(&slot.base);
            state.retire_population_storage(&slot.base)?;
            retired = true;
        }
        state.locals.remove(name);
    }
    if retired {
        state.stage_memory(memory);
    }
    Ok(state)
}

/// Applies a scope exit to every outcome a scope's body produced.
///
/// Every outcome leaves the scope, so every outcome retires it. The three
/// outcomes that carry no state — divergence, undefined behaviour, a runtime
/// error — have no successor to retire anything in.
pub(in crate::kernel) fn paths_after_scope_exit(
    paths: Vec<StatementExecutionPath>,
    declared: &[BindingName],
    assumptions: &PureFactContext,
) -> Vec<StatementExecutionPath> {
    if declared.is_empty() {
        return paths;
    }
    paths
        .into_iter()
        .map(|path| {
            let assumptions =
                &assumptions_with_path_context(assumptions, &path.facts, &path.obligations);
            let outcome = match path.outcome {
                StatementOutcome::Normal(state) => {
                    end_scope_automatic_lifetimes(&state, declared, assumptions)
                        .map(|state| StatementOutcome::Normal(Box::new(state)))
                }
                StatementOutcome::LoopTestFalse(state) => {
                    end_scope_automatic_lifetimes(&state, declared, assumptions)
                        .map(|state| StatementOutcome::LoopTestFalse(Box::new(state)))
                }
                StatementOutcome::Break(state) => {
                    end_scope_automatic_lifetimes(&state, declared, assumptions)
                        .map(|state| StatementOutcome::Break(Box::new(state)))
                }
                StatementOutcome::Continue(state) => {
                    end_scope_automatic_lifetimes(&state, declared, assumptions)
                        .map(|state| StatementOutcome::Continue(Box::new(state)))
                }
                StatementOutcome::Jump { target, state } => {
                    end_scope_automatic_lifetimes(&state, declared, assumptions).map(|state| {
                        StatementOutcome::Jump {
                            target,
                            state: Box::new(state),
                        }
                    })
                }
                StatementOutcome::Return { value, state } => {
                    end_scope_automatic_lifetimes(&state, declared, assumptions).map(|state| {
                        StatementOutcome::Return {
                            value,
                            state: Box::new(state),
                        }
                    })
                }
                StatementOutcome::Throw { value, state } => {
                    end_scope_automatic_lifetimes(&state, declared, assumptions).map(|state| {
                        StatementOutcome::Throw {
                            value,
                            state: Box::new(state),
                        }
                    })
                }
                outcome @ (StatementOutcome::VerificationDiverges
                | StatementOutcome::UndefinedBehavior(_)
                | StatementOutcome::RuntimeError(_)) => Ok(outcome),
            }
            .unwrap_or_else(StatementOutcome::RuntimeError);
            StatementExecutionPath {
                loop_invariant_correspondence: Default::default(),
                call_result: None,
                outcome,
                ..path
            }
        })
        .collect()
}

/// The execution judgment a statement is stepped under
/// (`docs/internals/kernel.md`, "Execution semantics"). One driver,
/// [`execute_statement_paths`], serves both; each place they differ is a
/// branch on this value.
pub(in crate::kernel) enum StatementJudgment<'generator, 'scope> {
    /// Concrete operational outcomes. A loop runs by unrolling its
    /// iterations. A contract-less inline helper's body runs under it.
    Executes,
    /// `ProgramStatementVerifies`: an annotated loop is stepped as its checked
    /// abstraction instead, from an environment's verified loop rule or from
    /// its own invariant and effect checks, and may end in
    /// `VerificationDiverges`. The generator names the identities an
    /// abstracted loop head invents.
    Verifies(&'generator mut KernelVariableGenerator<'scope>),
}

/// `statement` stepped under the concrete judgment, which unrolls loops.
pub(in crate::kernel) fn execute_execution_statement_paths(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    execute_statement_paths(
        state,
        statement,
        assumptions,
        execution_context,
        budget,
        &mut StatementJudgment::Executes,
    )
}

/// Steps `statement` under `judgment`. Every statement the judgment
/// contains, in a sequence, a branch, a loop body, a switch case or a
/// handler, is stepped under the same judgment.
pub(in crate::kernel) fn execute_statement_paths(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    // Keep a source block's sequence spine out of the large leaf-operation
    // frame. Adding a fact index must not multiply stack use per statement.
    if let ProgramStatement::Seq(statements) = statement {
        let second = statements.rest();
        let mut paths = Vec::new();
        for first_path in execute_statement_paths(
            state,
            statements.first(),
            assumptions,
            execution_context,
            budget,
            judgment,
        )? {
            let StatementExecutionPath {
                loop_invariant_correspondence: _,
                call_result: _,
                outcome,
                facts,
                obligations,
                borrow_evidence,
            } = first_path;
            match outcome {
                StatementOutcome::Normal(state) => {
                    paths.extend(execute_statement_paths_with_prefix(
                        &state,
                        &second,
                        assumptions,
                        execution_context,
                        &facts,
                        &obligations,
                        &borrow_evidence,
                        budget,
                        judgment,
                    )?);
                }
                // Control leaves the sequence with everything the first
                // statement's path established, its borrow evidence included.
                outcome @ (StatementOutcome::LoopTestFalse(_)
                | StatementOutcome::Break(_)
                | StatementOutcome::Continue(_)
                | StatementOutcome::Jump { .. }
                | StatementOutcome::Return { .. }
                | StatementOutcome::Throw { .. }
                | StatementOutcome::VerificationDiverges
                | StatementOutcome::UndefinedBehavior(_)
                | StatementOutcome::RuntimeError(_)) => paths.push(StatementExecutionPath {
                    loop_invariant_correspondence: Default::default(),
                    call_result: None,
                    outcome,
                    facts,
                    obligations,
                    borrow_evidence,
                }),
            }
        }
        budget.check_path_width(paths.len())?;
        return Ok(paths);
    }
    #[cfg(test)]
    let entry = state.path_link().id();
    let mut paths = execute_statement_paths_leaf_dispatch(
        state,
        statement,
        assumptions,
        execution_context,
        budget,
        judgment,
    )?;
    // Each atomic region ends at its one new point: its staged memory steps
    // are installed together here.
    for path in &mut paths {
        complete_staged_path(path);
        continue_held_since(state, statement, path);
    }
    #[cfg(test)]
    assert_one_point_per_region(entry, statement, &paths);
    Ok(paths)
}

/// Extend the record of what `entry` holds through `statement`, for the
/// statements that write only memory held in raw form or given up in the
/// step. A loop, or a call that ran the callee's body, has extended the record
/// itself; after any other statement the record does not name the exit.
fn continue_held_since(
    entry: &ExecutionState,
    statement: &ProgramStatement,
    path: &mut StatementExecutionPath,
) {
    let extends = matches!(
        statement,
        ProgramStatement::Declare { .. }
            | ProgramStatement::DeclareAggregate { .. }
            | ProgramStatement::CopyAggregate { .. }
            | ProgramStatement::InitializeScalarArray { .. }
            | ProgramStatement::Assign { .. }
            | ProgramStatement::Store { .. }
            | ProgramStatement::TypedStore { .. }
            | ProgramStatement::Update { .. }
            | ProgramStatement::StepValue { .. }
            | ProgramStatement::HeapAllocate { .. }
            | ProgramStatement::HeapFree { .. }
            | ProgramStatement::Call { .. }
            | ProgramStatement::CallResult { .. }
            | ProgramStatement::EndAutomaticLifetimes { .. }
            | ProgramStatement::Return(_)
    );
    let Some(exit) = path.outcome.state_mut() else {
        return;
    };
    let from = entry.path_link().id();
    let link = exit.path_link();
    let one_step = link.id() == from
        || match &*link.predecessors() {
            [step] if step.is_call_effect() => {
                matches!(&*step.predecessors(), [origin] if origin.id() == from)
            }
            [origin] => origin.id() == from,
            _ => false,
        };
    if extends && from.is_some() && one_step {
        exit.continue_held_since(entry);
    }
}

/// An atomic region reaches at most one new point: each path's exit is its
/// entry, or one point reached from the entry alone. A contract call reaches
/// two, its effect point and then its exit (`call(f, j).effect`, a
/// migration measure); a call executed through its body runs the callee's
/// regions, which are checked as they run.
#[cfg(test)]
fn assert_one_point_per_region(
    entry: Option<crate::kernel::program_point::ProgramPointId>,
    statement: &ProgramStatement,
    paths: &[StatementExecutionPath],
) {
    let Some(entry) = entry else {
        return;
    };
    if matches!(
        statement,
        ProgramStatement::If { .. }
            | ProgramStatement::Loop { .. }
            | ProgramStatement::Switch { .. }
            | ProgramStatement::TryCatchInt32 { .. }
            | ProgramStatement::UnwindCleanup { .. }
    ) {
        return;
    }
    let is_call = matches!(
        statement,
        ProgramStatement::Call { .. }
            | ProgramStatement::CallResult { .. }
            | ProgramStatement::CallConstruct { .. }
    );
    let reached_from_entry = |link: &crate::kernel::program_point::PathLink| {
        !link.predecessors().is_empty() && link.predecessor_ids().iter().all(|id| *id == entry)
    };
    for path in paths {
        let (StatementOutcome::Normal(exit)
        | StatementOutcome::LoopTestFalse(exit)
        | StatementOutcome::Break(exit)
        | StatementOutcome::Continue(exit)
        | StatementOutcome::Jump { state: exit, .. }
        | StatementOutcome::Return { state: exit, .. }
        | StatementOutcome::Throw { state: exit, .. }) = &path.outcome
        else {
            continue;
        };
        let link = exit.path_link();
        if link.id() == Some(entry) || reached_from_entry(link) {
            continue;
        }
        if is_call {
            if let [effect] = &*link.predecessors()
                && effect.is_call_effect()
            {
                assert!(
                    reached_from_entry(effect),
                    "{} reached its effect point through more than one new program point",
                    verification_operation_name(statement)
                );
                continue;
            }
            // A call through the callee's body.
            continue;
        }
        panic!(
            "{} reached more than one new program point",
            verification_operation_name(statement)
        );
    }
}

fn execute_statement_paths_leaf_dispatch(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    match judgment {
        // Profiling attributes a verification run's work to its leaf
        // statements; a branch and an abstracted loop are attributed to the
        // statements they step.
        StatementJudgment::Verifies(_)
            if !matches!(statement, ProgramStatement::If { .. })
                && !is_annotated_loop(statement) =>
        {
            crate::instrumentation::measure_operation(
                "kernel",
                "independent kernel execution",
                verification_operation_name(statement),
                || {
                    execute_execution_statement_leaf_paths(
                        state,
                        statement,
                        assumptions,
                        execution_context,
                        budget,
                        judgment,
                    )
                },
            )
        }
        _ => execute_execution_statement_leaf_paths(
            state,
            statement,
            assumptions,
            execution_context,
            budget,
            judgment,
        ),
    }
}

/// `statement` under `judgment`, after a prefix whose facts, obligations and
/// borrow evidence its paths carry first.
pub(in crate::kernel) fn execute_statement_paths_with_prefix(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    prefix_facts: &(impl ExecutionFactSource + ?Sized),
    prefix_obligations: &[ProofObligation],
    prefix_borrow_evidence: &CheckedBorrowCallEvidenceSequence,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let effective_assumptions =
        assumptions_with_path_context(assumptions, prefix_facts, prefix_obligations);
    let paths = execute_statement_paths(
        state,
        statement,
        &effective_assumptions,
        execution_context,
        budget,
        judgment,
    )?
    .into_iter()
    .filter_map(|path| {
        let (facts, obligations) = merge_execution_pure_facts_and_obligations(
            prefix_facts,
            prefix_obligations,
            &path.facts,
            &path.obligations,
            assumptions,
        )?;
        Some(StatementExecutionPath {
            loop_invariant_correspondence: Default::default(),
            call_result: None,
            outcome: path.outcome,
            facts,
            obligations,
            borrow_evidence: crate::kernel::borrows::concat_checked_borrow_evidence(
                prefix_borrow_evidence,
                &path.borrow_evidence,
            ),
        })
    })
    .collect::<Vec<_>>();
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// Run the loop's one update after the body scopes have been exited.
/// Both normal completion and `continue` reach this region; other transfers
/// retain their successor without evaluating the update.
pub(in crate::kernel) fn paths_after_loop_update(
    paths: Vec<StatementExecutionPath>,
    update: Option<&ProgramStatement>,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let Some(update) = update else {
        return Ok(paths);
    };
    let mut successors = Vec::new();
    for path in paths {
        let (state, continued) = match &path.outcome {
            StatementOutcome::Normal(state) => (state, false),
            StatementOutcome::Continue(state) => (state, true),
            _ => {
                successors.push(path);
                continue;
            }
        };
        for mut successor in execute_statement_paths_with_prefix(
            state,
            update,
            assumptions,
            execution_context,
            &path.facts,
            &path.obligations,
            &path.borrow_evidence,
            budget,
            judgment,
        )? {
            if continued && let StatementOutcome::Normal(state) = successor.outcome {
                successor.outcome = StatementOutcome::Continue(state);
            }
            successors.push(successor);
        }
    }
    Ok(successors)
}

/// A loop with invariant, effect or termination checks: the verification
/// judgment steps it as its checked abstraction.
fn is_annotated_loop(statement: &ProgramStatement) -> bool {
    matches!(
        statement,
        ProgramStatement::Loop {
            invariant_checks,
            effect_checks,
            ranking_measures,
            structural_measure,
            ..
        } if !invariant_checks.is_empty()
            || !effect_checks.is_empty()
            || !ranking_measures.is_empty()
            || structural_measure.is_some()
    )
}

fn verification_operation_name(statement: &ProgramStatement) -> &'static str {
    match statement {
        ProgramStatement::Skip => "verification statement: skip",
        ProgramStatement::DeclareStatic { .. } => "verification statement: declare static",
        ProgramStatement::Break => "verification statement: break",
        ProgramStatement::LoopTest { .. } => "verification statement: loop test",
        ProgramStatement::Continue => "verification statement: continue",
        ProgramStatement::Goto { .. } => "verification statement: goto",

        ProgramStatement::EndAutomaticLifetimes { .. } => {
            "verification statement: automatic lifetime end"
        }
        ProgramStatement::Declare { .. } => "verification statement: declare",
        ProgramStatement::DeclareAggregate { .. } => "verification statement: declare aggregate",
        ProgramStatement::CopyAggregate { .. } => "verification statement: aggregate copy",
        ProgramStatement::InitializeScalarArray { .. } => {
            "verification statement: scalar array initialization"
        }
        ProgramStatement::Assign { .. } => "verification statement: assign",
        ProgramStatement::CallConstruct { .. } => "verification statement: call construct",
        ProgramStatement::Call { .. } | ProgramStatement::CallResult { .. } => {
            "verification statement: call"
        }
        ProgramStatement::HeapAllocate { .. } => "verification statement: heap allocate",
        ProgramStatement::HeapFree { .. } => "verification statement: heap free",
        ProgramStatement::AssertSeparate { .. } => "verification statement: assert separate",
        ProgramStatement::Assert { .. } => "verification statement: assert",
        ProgramStatement::CreateClosure { .. } => "verification statement: closure creation",
        ProgramStatement::BuiltinConstantP { .. } => "verification statement: __builtin_constant_p",
        ProgramStatement::StepValue { .. } => "verification statement: step value",
        ProgramStatement::Return(_) => "verification statement: return",
        ProgramStatement::Throw(_) | ProgramStatement::ThrowOpaque(_) => {
            "verification statement: throw"
        }
        ProgramStatement::TryCatchInt32 { .. } => "verification statement: int32 handler",
        ProgramStatement::UnwindCleanup { .. } => "verification statement: unwind cleanup",
        ProgramStatement::Store { .. } => "verification statement: store",
        ProgramStatement::TypedStore { .. } => "verification statement: typed store",
        ProgramStatement::Update { .. } => "verification statement: update",
        ProgramStatement::Loop { .. } => "verification statement: loop",
        ProgramStatement::Switch { .. } => "verification statement: switch",
        ProgramStatement::If { .. } => "verification statement: if",
        ProgramStatement::Seq(_) => "verification statement: sequence",
    }
}

fn execute_execution_statement_leaf_paths(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    budget.install_program_byte_order(execution_context.environment.byte_order());
    if let Some(pending) = &state.pending_thread_create {
        if let Some(resolved) = pending.resolve(state, assumptions) {
            return execute_statement_paths(
                &resolved,
                statement,
                assumptions,
                execution_context,
                budget,
                judgment,
            );
        }
        match statement {
            ProgramStatement::Declare {
                name,
                initializer: None,
                program_type,
                ..
            } if program_type.is_integer_up_to_64_bits()
                && !pending.protects_local(state, name) =>
            {
                let mut bare = state.clone();
                bare.pending_thread_create = None;
                let mut paths = execute_statement_paths(
                    &bare,
                    statement,
                    assumptions,
                    execution_context,
                    budget,
                    judgment,
                )?;
                for path in &mut paths {
                    if let StatementOutcome::Normal(next) = &mut path.outcome {
                        if let Some(slot) = next.locals.slot(name)
                            && let Some(bytes) = next
                                .memory()
                                .block_allocation_size(&slot.base)
                                .and_then(AllocationSize::constant_bytes)
                        {
                            next.pending_thread_create = Some(pending.with_delta(
                                super::super::threads::PendingThreadMemoryDelta::Declare {
                                    block: slot.base.clone(),
                                    bytes,
                                },
                            ));
                        } else {
                            path.outcome =
                                StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                                    "pending pthread create cannot retain this local declaration"
                                        .to_string(),
                                ));
                        }
                    }
                }
                return Ok(paths);
            }
            ProgramStatement::Assign {
                name, expression, ..
            } if matches!(
                expression,
                ProgramExpression::Value(_)
                    | ProgramExpression::Variable(_)
                    | ProgramExpression::StepResult { .. }
            ) && state.locals.slot(name).is_some()
                && !pending.protects_local(state, name) =>
            {
                let mut bare = state.clone();
                bare.pending_thread_create = None;
                let mut paths = execute_statement_paths(
                    &bare,
                    statement,
                    assumptions,
                    execution_context,
                    budget,
                    judgment,
                )?;
                for path in &mut paths {
                    if let StatementOutcome::Normal(next) = &mut path.outcome {
                        if let (Some(slot), Some(value)) =
                            (next.locals.slot(name), next.locals.get(name))
                        {
                            next.pending_thread_create = Some(pending.with_delta(
                                super::super::threads::PendingThreadMemoryDelta::Store {
                                    pointer: slot.clone(),
                                    value: value.clone().into_native(),
                                },
                            ));
                        } else {
                            path.outcome =
                                StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                                    "pending pthread create cannot retain this local assignment"
                                        .to_string(),
                                ));
                        }
                    }
                }
                return Ok(paths);
            }
            ProgramStatement::TypedStore { .. } if pending.has_local_handle_slot(state) => {}
            ProgramStatement::Skip
            | ProgramStatement::DeclareStatic { .. }
            | ProgramStatement::Seq(_) => {}
            ProgramStatement::If { condition, .. }
                if super::super::functions::program_expression_is_state_independent(condition) => {}
            _ => {
                budget.consume_statement_step()?;
                return Ok(vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                        "resolve the pending pthread create status before this C operation"
                            .to_string(),
                    )),
                    Vec::new().into(),
                    Vec::new(),
                )]);
            }
        }
    }
    // `Seq` is the tree representation of a source block, not an executed C
    // statement. Charging it made the statement budget depend on tree shape
    // and counted every straight-line source statement twice.
    if !matches!(statement, ProgramStatement::Seq(_)) {
        budget.consume_statement_step()?;
    }
    let paths = match statement {
        ProgramStatement::Skip => vec![StatementExecutionPath::new(
            StatementOutcome::Normal(Box::new(state.clone())),
            Vec::new().into(),
            Vec::new(),
        )],
        ProgramStatement::DeclareStatic { names } => {
            let mut state = state.clone();
            for name in names {
                crate::instrumentation::record_deterministic_work(1);
                state.locals.hide_ended_scopes_at_declaration(name);
                state.locals.index_source_binding(name);
            }
            vec![StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(state)),
                Vec::new().into(),
                Vec::new(),
            )]
        }
        ProgramStatement::Break => vec![StatementExecutionPath::new(
            StatementOutcome::Break(Box::new(state.clone())),
            Vec::new().into(),
            Vec::new(),
        )],
        ProgramStatement::Continue => vec![StatementExecutionPath::new(
            StatementOutcome::Continue(Box::new(state.clone())),
            Vec::new().into(),
            Vec::new(),
        )],
        ProgramStatement::Goto {
            target,
            exited_locals,
        } => vec![StatementExecutionPath::new(
            match end_scope_automatic_lifetimes(state, exited_locals, assumptions) {
                Ok(state) => StatementOutcome::Jump {
                    target: *target,
                    state: Box::new(state),
                },
                Err(refusal) => StatementOutcome::RuntimeError(refusal),
            },
            Vec::new().into(),
            Vec::new(),
        )],
        ProgramStatement::EndAutomaticLifetimes { names, steps } => {
            vec![StatementExecutionPath::new(
                match stage_scope_automatic_lifetimes(state, names, assumptions)
                    .and_then(|next| stage_aggregate_step_lifetimes(&next, steps))
                {
                    Ok(state) => StatementOutcome::Normal(Box::new(state)),
                    Err(refusal) => StatementOutcome::RuntimeError(refusal),
                },
                Vec::new().into(),
                Vec::new(),
            )]
        }

        ProgramStatement::Declare {
            name,
            program_type,
            volatile,
            pointee_volatile,
            constant,
            pointee_constant,
            initializer,
            zero_fill,
            declared_class,
        } => {
            if let Some(fill) = zero_fill
                && *constant
                && let Some(element_type) = program_type.array_leaf_type()
                && initializer.is_none()
            {
                let declared = declare_local(
                    state,
                    name,
                    *program_type,
                    *volatile,
                    *pointee_volatile,
                    true,
                    *pointee_constant,
                    declared_class.clone(),
                    assumptions,
                );
                return match declared {
                    Ok(declared) => scalar_arrays::construct_const(
                        state,
                        &declared,
                        name,
                        element_type,
                        fill,
                        assumptions,
                        budget,
                    ),
                    Err(error) => Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(error),
                        Vec::new().into(),
                        Vec::new(),
                    )]),
                };
            }
            let outcome = if *program_type == ProgramType::Void {
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
            } else {
                match declare_local(
                    state,
                    name,
                    *program_type,
                    *volatile,
                    *pointee_volatile,
                    *constant,
                    *pointee_constant,
                    declared_class.clone(),
                    assumptions,
                )
                .and_then(|state| match zero_fill {
                    Some(zero_fill) => zero_fill_declared_array(state, name, zero_fill),
                    None => Ok(state),
                }) {
                    Ok(state) => StatementOutcome::Normal(Box::new(
                        note_declared_population_storage(state, name),
                    )),
                    Err(refusal) => StatementOutcome::RuntimeError(refusal),
                }
            };
            if let (Some(expression), StatementOutcome::Normal(declared)) = (initializer, &outcome)
            {
                if zero_fill.is_some() || matches!(program_type, ProgramType::Array(..)) {
                    return Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        Vec::new().into(),
                        Vec::new(),
                    )]);
                }
                // A fresh block changes no cell the initializer reads, so it
                // is read at the region's entry, unless it names the object
                // being declared (`void *p = &p;`).
                let mut mentioned = BTreeSet::new();
                crate::kernel::termination::collect_program_expression_variables(
                    expression,
                    &mut mentioned,
                );
                let evaluation_state = if mentioned.contains(name) {
                    declared.as_ref()
                } else {
                    state
                };
                let mut paths = Vec::new();
                for path in evaluate_expression_value_paths(
                    evaluation_state,
                    expression,
                    assumptions,
                    budget,
                )? {
                    match path.outcome {
                        ExpressionOutcome::Value(value) => {
                            let lvalue = LValue::local_with_qualifiers(
                                name.clone(),
                                *program_type,
                                *volatile,
                                *pointee_volatile,
                            )
                            .with_constant(*constant)
                            .with_pointee_constant(*pointee_constant);
                            paths.extend(write_program_lvalue_paths_for_initialization(
                                declared,
                                lvalue,
                                value,
                                path.facts,
                                path.obligations,
                                assumptions,
                                budget,
                                true,
                                Default::default(),
                            )?);
                        }
                        ExpressionOutcome::UndefinedBehavior(error) => {
                            paths.push(StatementExecutionPath::new(
                                StatementOutcome::UndefinedBehavior(error),
                                path.facts,
                                path.obligations,
                            ))
                        }
                        ExpressionOutcome::RuntimeError(error) => {
                            paths.push(StatementExecutionPath::new(
                                StatementOutcome::RuntimeError(error),
                                path.facts,
                                path.obligations,
                            ))
                        }
                    }
                }
                if *constant {
                    for path in &mut paths {
                        if let StatementOutcome::Normal(state) = &mut path.outcome {
                            let block = state
                                .locals
                                .slot(name)
                                .expect("initialized scalar slot")
                                .base
                                .clone();
                            state.stage_memory(
                                state.memory().clone().freeze_declared_scalar(&block),
                            );
                        }
                    }
                }
                for path in &mut paths {
                    complete_staged_path(path);
                }
                paths
            } else {
                let outcome = match outcome {
                    StatementOutcome::Normal(mut state)
                        if *constant
                            && initializer.is_none()
                            && zero_fill.is_none()
                            && (state.locals.is_uninitialized_object(name)
                                || state.locals.is_array_object(name)) =>
                    {
                        let block = state
                            .locals
                            .slot(name)
                            .expect("declared automatic slot")
                            .base
                            .clone();
                        state.stage_memory(
                            state.memory().clone().freeze_declared_object(&block, None),
                        );
                        StatementOutcome::Normal(state)
                    }
                    outcome => outcome,
                };
                let mut path = StatementExecutionPath::new(outcome, Vec::new().into(), Vec::new());
                complete_staged_path(&mut path);
                vec![path]
            }
        }
        ProgramStatement::DeclareAggregate {
            name,
            layout,
            kind,
            declared_class,
        } => {
            let declared = match kind {
                AggregateDeclarationKind::Local
                | AggregateDeclarationKind::ConstructionDestination => declare_aggregate_local(
                    state,
                    name,
                    layout,
                    declared_class.clone(),
                    assumptions,
                ),
                AggregateDeclarationKind::Constructor => {
                    begin_aggregate_construction(state, name, layout, assumptions, budget)?
                }
            };
            let mut facts = Vec::new();
            let outcome = match declared {
                Ok(declared) => {
                    if *kind == AggregateDeclarationKind::ConstructionDestination
                        && name.local_id().is_some_and(LocalBindingId::is_temporary)
                        && let Some(ledger) = state.borrow_ledger()
                    {
                        // A new hidden automatic object cannot be part of a
                        // borrow admitted before its lifetime began. Retain the
                        // exact pre-declaration footprint: a later borrow of
                        // the object still changes the write prerequisite.
                        let pointer = declared.locals.slot(name).expect("new construction slot");
                        let bytes = layout.size_bytes();
                        if let Ok(signed_bytes) = i32::try_from(bytes) {
                            let range = MemoryRange::object(
                                pointer.clone(),
                                crate::kernel::LayoutSize::Bytes(signed_bytes as u32),
                            );
                            facts.extend(
                                ledger
                                    .memory_access_requirement(&range)
                                    .map(ExecutionPureFact::certified),
                            );
                        }
                        // Modular effects can name the complete object as one
                        // aggregate element instead of a contiguous byte range.
                        if bytes != 0 && bytes != 1 {
                            let range = MemoryRange::from_bound_operands(
                                pointer.clone(),
                                0u32.into(),
                                1u32.into(),
                                bytes,
                                crate::kernel::RangeIndexKind::Int32,
                            );
                            facts.extend(
                                ledger
                                    .memory_access_requirement(&range)
                                    .map(ExecutionPureFact::certified),
                            );
                        }
                    }
                    StatementOutcome::Normal(Box::new(note_declared_population_storage(
                        declared, name,
                    )))
                }
                Err(refusal) => StatementOutcome::RuntimeError(refusal),
            };
            vec![StatementExecutionPath::new(
                outcome,
                facts.into(),
                Vec::new(),
            )]
        }
        ProgramStatement::CopyAggregate {
            target,
            source,
            layout,
        } => {
            let mut paths = execute_program_aggregate_copy_paths(
                state,
                state,
                target,
                source,
                layout,
                AggregateCopyDestination::Assignment,
                assumptions,
                budget,
            )?;
            for path in &mut paths {
                complete_staged_path(path);
            }
            paths
        }
        ProgramStatement::InitializeScalarArray {
            target,
            source,
            element_type,
            count,
            copy,
            fresh,
        } => scalar_arrays::execute(
            state,
            target,
            source,
            *element_type,
            *count,
            *copy,
            *fresh,
            assumptions,
            budget,
        )?,
        ProgramStatement::Assign {
            name,
            expression,
            source,
            prior_result,
        } => {
            // A postfix update keeps the value the assignment replaces as its
            // step's result: one read of the local, as the program reads it.
            let prior = match prior_result {
                Some(step) => {
                    let reads = evaluate_expression_value_paths(
                        state,
                        &crate::kernel::program_expression::variable(name.clone()),
                        assumptions,
                        budget,
                    )?;
                    match reads.as_slice() {
                        [
                            ExpressionPath {
                                outcome: ExpressionOutcome::Value(value),
                                ..
                            },
                        ] => Some((*step, value.clone())),
                        _ => {
                            return Ok(vec![StatementExecutionPath::new(
                                StatementOutcome::RuntimeError(RuntimeError::UnboundVariable(
                                    format!("`{name}` has no single value before its update"),
                                )),
                                Vec::new().into(),
                                Vec::new(),
                            )]);
                        }
                    }
                }
                None => None,
            };
            let mut paths = execute_program_lvalue_assignment_paths(
                state,
                &crate::kernel::program_expression::variable(name.clone()),
                expression,
                assumptions,
                budget,
            )?;
            for path in &mut paths {
                if let StatementOutcome::Normal(after) = &mut path.outcome {
                    if let Some(fact) = source.completed(state, after, name) {
                        path.facts.push(fact);
                    }
                    if let Some((step, value)) = &prior {
                        after.set_retained_step_result(*step, value.clone());
                    }
                }
            }
            paths
        }
        ProgramStatement::CallConstruct {
            target,
            function_name,
            arguments,
        } => execute_program_call_construct_paths(
            state,
            target,
            function_name,
            arguments,
            assumptions,
            execution_context,
            budget,
        )?,
        ProgramStatement::Call {
            reference_binding: Some(binding),
            arguments,
            ..
        } => super::super::loops::execute_reference_binding_paths(
            state,
            &binding.contract,
            arguments,
            assumptions,
            execution_context,
            budget,
        )?,
        ProgramStatement::Call {
            function_name,
            arguments,
            callee,
            dispatch,
            ..
        } => execute_program_call_paths(
            state,
            None,
            function_name,
            *dispatch,
            callee.as_ref(),
            arguments,
            assumptions,
            execution_context,
            budget,
        )?,
        // A call inside the expression of the statement that follows: the
        // term it returned is that statement's `CallResult { call }`.
        ProgramStatement::CallResult {
            aggregate_layout,
            call,
            function_name,
            arguments,
            result_type,
            result_aggregate_layout,
            result_pointee_constant: _,
            allocated_object,
            dispatch,
            callee,
            ..
        } => {
            if let Some(expected) = result_aggregate_layout {
                let actual = execution_context
                    .environment
                    .get_call_function(function_name, *dispatch)
                    .and_then(|function| function.return_aggregate_layout());
                if actual != Some(expected) {
                    return Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        Vec::new().into(),
                        Vec::new(),
                    )]);
                }
            }
            let allocator = callee
                .is_none()
                .then(|| ModeledAllocator::named(function_name))
                .flatten()
                .filter(|_| {
                    execution_context
                        .environment
                        .get_call_function(function_name, *dispatch)
                        .is_none()
                });
            let mut paths = if let Some(allocator) = allocator {
                if execution_context
                    .environment
                    .selected_call_contract
                    .is_some()
                {
                    return Ok(vec![StatementExecutionPath::new(
                        StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                            "step(Contract) requires a function-pointer call".into(),
                        )),
                        Vec::new().into(),
                        Vec::new(),
                    )]);
                }
                match allocator {
                    ModeledAllocator::Realloc => execute_program_realloc_result_paths(
                        state,
                        *result_type,
                        arguments,
                        assumptions,
                        budget,
                    )?,
                    ModeledAllocator::Malloc | ModeledAllocator::Calloc => {
                        execute_program_allocation_result_paths(
                            state,
                            *result_type,
                            allocator,
                            arguments,
                            allocated_object.as_ref(),
                            assumptions,
                            budget,
                        )?
                    }
                }
            } else {
                execute_program_call_paths(
                    state,
                    Some(*call),
                    function_name,
                    *dispatch,
                    callee.as_ref(),
                    arguments,
                    assumptions,
                    ExecutionContext {
                        aggregate_call_result: aggregate_layout.as_ref(),
                        ..execution_context
                    },
                    budget,
                )?
            };
            for path in &mut paths {
                let Some(returned) = path.call_result.as_ref() else {
                    continue;
                };
                let retained_value = &returned.value;
                // The result has the callee's declared type, as it would
                // assigned to a local of that type.
                let value = match result_type {
                    // The callee already formed a value of this scalar type.
                    // An unchanged type keeps that producer, not an exported
                    // and re-imported arithmetic tree.
                    Some(program_type)
                        if !program_type.is_thin_pointer()
                            && *program_type == retained_value.program_type() =>
                    {
                        retained_value.clone().into()
                    }
                    Some(program_type) => {
                        match crate::kernel::eval::coerce_program_value_to_type(
                            retained_value.native().into_owned(),
                            *program_type,
                            &mut path.obligations,
                            assumptions,
                        ) {
                            Some(value) => retained_value.retain_checked_pointer(value),
                            None => {
                                path.outcome =
                                    StatementOutcome::RuntimeError(RuntimeError::TypeMismatch);
                                continue;
                            }
                        }
                    }
                    None => retained_value.clone().into(),
                };
                if let Some(result_layout) = aggregate_layout {
                    if let StatementOutcome::Normal(state) = &mut path.outcome {
                        let Some(pointer) = value.pointer() else {
                            path.outcome =
                                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch);
                            continue;
                        };
                        let pointer = pointer.address().clone();
                        // A generic struct's size is a term, not a number.
                        let size = result_layout.layout.size();
                        // Modular calls finish the temporary as part of their exit.
                        // An inline body still needs this finalization here.
                        let frozen = state.memory().clone().freeze_aggregate_result(
                            &pointer.base,
                            result_layout.declared_class.clone(),
                        );
                        if !frozen.same_storage_roots(state.memory()) {
                            state.set_memory(frozen);
                        }
                        let owner =
                            ResourceFact::own_memory(MemoryRange::object(pointer.clone(), size));
                        if state.resources.exact_count(&owner) == 0 {
                            state.resources = state.resources.clone().unchecked_with_fact(owner);
                        }
                        state.aggregate_step_objects.insert(*call, pointer);
                        state.set_retained_step_result(*call, value);
                    }
                    continue;
                }
                if let StatementOutcome::Normal(state) = &mut path.outcome {
                    state.set_retained_step_result(*call, value);
                }
            }
            paths
        }
        ProgramStatement::HeapAllocate {
            target,
            bytes,
            zeroed,
            object_type,
            ends_program_on_failure,
        } => execute_program_heap_allocate_paths(
            state,
            target,
            bytes,
            *zeroed,
            object_type.as_ref(),
            *ends_program_on_failure,
            assumptions,
            budget,
        )?,
        ProgramStatement::HeapFree { pointer } => {
            execute_program_heap_free_paths(state, pointer, assumptions, budget)?
        }
        ProgramStatement::AssertSeparate {
            left,
            right,
            access_types,
            label,
        } => execute_assert_separate(
            state,
            [left, right],
            *access_types,
            label,
            assumptions,
            budget,
        )?,
        ProgramStatement::Assert {
            condition: ProgramExpression::Equal(left, right),
            exact: true,
            label,
        } => {
            execute_assert_exact_equal(state, [left, right], label.as_deref(), assumptions, budget)?
        }
        ProgramStatement::Assert {
            condition, label, ..
        } => execute_program_assert_paths(state, condition, label.as_deref(), assumptions, budget)?,
        ProgramStatement::CreateClosure {
            step,
            closure,
            captures,
            ..
        } => execute_create_closure(
            state,
            *step,
            closure,
            captures,
            assumptions,
            execution_context.environment,
            budget,
        )?,
        ProgramStatement::BuiltinConstantP { step } => {
            let value = crate::kernel::RetainedInt32::variable(budget.allocate_kernel_variable()?);
            let equals = |constant| {
                Box::new(Proposition::condition_is(
                    StoredConditionTerm::word32_compare_views(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [
                            value.operand_view(),
                            MachineOperandView::Shared(&super::operators::int32_literal(constant)),
                        ],
                    ),
                    true,
                ))
            };
            let possible_values = Proposition::Or(equals(0), equals(1));
            let mut next = state.clone();
            next.set_step_result(*step, ProgramValue::Int32(value));
            vec![StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(next)),
                vec![ExecutionPureFact::certified(possible_values)].into(),
                Vec::new(),
            )]
        }
        // The operator's value on this path is the step's result, with the
        // operator's type as an assignment would give it.
        ProgramStatement::StepValue {
            aggregate_layout,
            steps,
            expression,
            value_type,
            ..
        } => {
            if let Some(layout) = aggregate_layout {
                execute_program_aggregate_step_paths(
                    state,
                    steps,
                    expression,
                    layout,
                    assumptions,
                    budget,
                )?
            } else {
                let mut paths = Vec::new();
                for mut path in
                    evaluate_expression_value_paths(state, expression, assumptions, budget)?
                {
                    let outcome = match path.outcome {
                        ExpressionOutcome::Value(value) => {
                            if value.shared().is_some()
                                && (value.float().is_some()
                                    || (matches!(
                                        value.program_type(),
                                        ProgramType::Int64 | ProgramType::UInt64
                                    ) && !value.is_pointer_integer()))
                                && value_type.is_none_or(|ty| ty == value.program_type())
                            {
                                let mut next = state.clone();
                                for step in steps {
                                    next.set_retained_step_result(*step, value.clone());
                                }
                                StatementOutcome::Normal(Box::new(next))
                            } else {
                                let retained_direct = value
                                    .shared()
                                    .filter(|root| {
                                        root.ty() == &KernelType::Bool
                                            || matches!(root.ty(), KernelType::Algebraic(_))
                                    })
                                    .cloned();
                                let retained_pointer = value
                                    .shared()
                                    .filter(|root| root.pointer_payload().is_some())
                                    .cloned();
                                let value = value.into_native();
                                let value = match value_type {
                                    Some(value_type) => {
                                        crate::kernel::eval::coerce_program_value_to_type(
                                            value,
                                            *value_type,
                                            &mut path.obligations,
                                            assumptions,
                                        )
                                    }
                                    None => Some(value),
                                };
                                match value {
                                    Some(value) => {
                                        let mut next = state.clone();
                                        let value = if let Some(root) = retained_direct
                                            && ExecutionValue::Shared(root.clone()).program_type()
                                                == value.program_type()
                                        {
                                            ExecutionValue::Shared(root)
                                        } else {
                                            match retained_pointer {
                                                Some(root) => ExecutionValue::Shared(root)
                                                    .retain_checked_pointer(value),
                                                None => ExecutionValue::from(value)
                                                    .retain_pointer_result()
                                                    .retain_float_result(),
                                            }
                                        };
                                        for step in steps {
                                            next.set_retained_step_result(*step, value.clone());
                                        }
                                        StatementOutcome::Normal(Box::new(next))
                                    }
                                    None => {
                                        StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
                                    }
                                }
                            }
                        }
                        ExpressionOutcome::UndefinedBehavior(error) => {
                            StatementOutcome::UndefinedBehavior(error)
                        }
                        ExpressionOutcome::RuntimeError(error) => {
                            StatementOutcome::RuntimeError(error)
                        }
                    };
                    paths.push(StatementExecutionPath::new(
                        outcome,
                        path.facts,
                        path.obligations,
                    ));
                }
                paths
            }
        }
        ProgramStatement::Seq(_) => unreachable!("sequences dispatch before leaf execution"),
        ProgramStatement::Return(ProgramExpression::Value(value))
            if value.program_type() == ProgramType::Void =>
        {
            let outcome = if let Some(refusal) = return_authority_refusal(state) {
                refusal
            } else if state.memory().has_pending_heap_allocation() {
                StatementOutcome::RuntimeError(RuntimeError::UnresolvedAllocationOutcome)
            } else {
                StatementOutcome::Return {
                    value: ProgramValue::Void.into(),
                    state: Box::new(state.clone()),
                }
            };
            vec![StatementExecutionPath::new(
                outcome,
                Vec::new().into(),
                Vec::new(),
            )]
        }
        ProgramStatement::Return(expression) => {
            execute_program_return_expression_paths(state, expression, assumptions, budget)?
        }
        ProgramStatement::ThrowOpaque(payload_type) => {
            let outcome = if payload_type.is_enum() {
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
            } else if let Some(refusal) = return_authority_refusal(state) {
                refusal
            } else {
                let variable = budget.allocate_kernel_variable()?;
                StatementOutcome::Throw {
                    value: crate::kernel::functions::symbolic_call_result(
                        ProgramType::Parameter(*payload_type),
                        variable,
                    )
                    .into(),
                    state: Box::new(state.clone()),
                }
            };
            vec![StatementExecutionPath::new(
                outcome,
                Vec::new().into(),
                Vec::new(),
            )]
        }
        ProgramStatement::Throw(expression) => {
            let mut paths = Vec::new();
            for path in evaluate_expression_value_paths(state, expression, assumptions, budget)? {
                let outcome = match path.outcome {
                    ExpressionOutcome::Value(value)
                        if matches!(
                            value.program_type(),
                            ProgramType::Int32 | ProgramType::Parameter(_)
                        ) =>
                    {
                        if let Some(refusal) = return_authority_refusal(state) {
                            refusal
                        } else {
                            StatementOutcome::Throw {
                                value: value.into(),
                                state: Box::new(state.clone()),
                            }
                        }
                    }
                    ExpressionOutcome::Value(_) => {
                        StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
                    }
                    ExpressionOutcome::UndefinedBehavior(error) => {
                        StatementOutcome::UndefinedBehavior(error)
                    }
                    ExpressionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                };
                paths.push(StatementExecutionPath::new(
                    outcome,
                    path.facts,
                    path.obligations,
                ));
            }
            paths
        }
        ProgramStatement::TryCatchInt32 {
            try_body,
            binding,
            handler,
            ..
        } => {
            let mut paths = Vec::new();
            for try_path in execute_statement_paths(
                state,
                try_body,
                assumptions,
                execution_context,
                budget,
                judgment,
            )? {
                if let StatementOutcome::Throw {
                    value,
                    state: thrown_state,
                } = &try_path.outcome
                    && value.program_type() == ProgramType::Int32
                {
                    if thrown_state.locals.contains_name(binding) {
                        paths.push(StatementExecutionPath {
                            loop_invariant_correspondence: Default::default(),
                            call_result: None,
                            outcome: StatementOutcome::RuntimeError(
                                RuntimeError::FunctionContract(format!(
                                    "int32 handler binding `{binding}` is not fresh"
                                )),
                            ),
                            facts: try_path.facts,
                            obligations: try_path.obligations,
                            borrow_evidence: try_path.borrow_evidence,
                        });
                        continue;
                    }
                    let bound_handler = program_seq(
                        program_declare(binding.clone(), ProgramType::Int32),
                        program_seq(
                            program_assign(
                                binding.clone(),
                                ProgramExpression::value(value.clone()),
                            ),
                            (**handler).clone(),
                        ),
                    );
                    paths.extend(execute_statement_paths_with_prefix(
                        thrown_state,
                        &bound_handler,
                        assumptions,
                        execution_context,
                        &try_path.facts,
                        &try_path.obligations,
                        &try_path.borrow_evidence,
                        budget,
                        judgment,
                    )?);
                } else {
                    paths.push(try_path);
                }
            }
            paths
        }
        // On an int32 exceptional exit, the cleanup runs in the thrown state
        // and the same exception continues: `cleanup; throw <payload>`.
        ProgramStatement::UnwindCleanup { body, cleanup } => {
            let mut paths = Vec::new();
            for body_path in execute_statement_paths(
                state,
                body,
                assumptions,
                execution_context,
                budget,
                judgment,
            )? {
                if let StatementOutcome::Throw {
                    value,
                    state: thrown_state,
                } = &body_path.outcome
                    && value.program_type() == ProgramType::Int32
                {
                    let unwinding = crate::kernel::program_unwind_continuation(
                        cleanup,
                        ProgramExpression::value(value.clone()),
                    );
                    paths.extend(execute_statement_paths_with_prefix(
                        thrown_state,
                        &unwinding,
                        assumptions,
                        execution_context,
                        &body_path.facts,
                        &body_path.obligations,
                        &body_path.borrow_evidence,
                        budget,
                        judgment,
                    )?);
                } else {
                    paths.push(body_path);
                }
            }
            paths
        }
        ProgramStatement::Store { pointer, value } => execute_program_lvalue_assignment_paths(
            state,
            &ProgramExpression::Load(Box::new(pointer.clone())),
            value,
            assumptions,
            budget,
        )?,
        ProgramStatement::TypedStore {
            pointer,
            value,
            value_type,
            access_class,
            volatile,
            pointee_constant,
            source,
        } => execute_program_lvalue_assignment_paths_with_source(
            state,
            &ProgramExpression::TypedLoad {
                pointer: Box::new(pointer.clone()),
                value_type: *value_type,
                volatile: *volatile,
                pointee_constant: *pointee_constant,
                access_class: access_class.clone(),
                source: Default::default(),
            },
            value,
            assumptions,
            budget,
            source.clone(),
        )?,
        ProgramStatement::Update {
            target,
            operator,
            operand,
        } => execute_program_lvalue_update_paths(
            state,
            target,
            *operator,
            operand,
            assumptions,
            budget,
        )?,
        ProgramStatement::If { condition, .. } | ProgramStatement::LoopTest { condition, .. } => {
            let mut paths = Vec::new();
            for condition_path in
                evaluate_retained_condition_paths(state, condition, assumptions, budget)?
            {
                let ExecutionValuePath {
                    outcome,
                    facts,
                    mut obligations,
                } = condition_path;
                // A branch decides a comparison's requirement from what held
                // before the test, here as where a proof reaches the branch.
                obligations.retain(|obligation| {
                    !(obligation.is_pointer_comparison()
                        && obligation.comparison_is_stated(assumptions))
                });
                match outcome {
                    ExpressionOutcome::Value(value) => {
                        let truthiness_paths = retained_program_truthiness_paths(
                            value,
                            facts,
                            obligations,
                            assumptions,
                        );
                        for mut truthiness_path in truthiness_paths {
                            let path_assumptions = assumptions_with_path_context(
                                assumptions,
                                &truthiness_path.facts,
                                &truthiness_path.obligations,
                            );
                            let branch_state = resolve_pending_heap_allocations_recording(
                                state,
                                &path_assumptions,
                                &mut truthiness_path.obligations,
                            );
                            let branch_state =
                                crate::kernel::publication::resolve_observed_publications(
                                    &branch_state,
                                    &path_assumptions,
                                );
                            let branch_state = if let Some(pending) =
                                &branch_state.pending_thread_create
                            {
                                match pending.resolve(&branch_state, &path_assumptions) {
                                    Some(resolved) => resolved,
                                    None => {
                                        paths.push(StatementExecutionPath::new(StatementOutcome::RuntimeError(RuntimeError::FunctionContract(
                                                "C branch does not decide the pending pthread create status".to_string(),
                                            )), truthiness_path.facts, truthiness_path.obligations));
                                        continue;
                                    }
                                }
                            } else {
                                branch_state
                            };
                            // The condition's call results end with it.
                            let branch_state = without_read_step_results(branch_state, condition);
                            // A test carries its own exit reason. End its
                            // temporaries on either decision, without manufacturing
                            // a source `break` or an extra statement theorem.
                            if let ProgramStatement::LoopTest {
                                aggregate_steps, ..
                            } = statement
                            {
                                let outcome = match end_aggregate_step_lifetimes(
                                    &branch_state,
                                    aggregate_steps,
                                ) {
                                    Ok(next) if truthiness_path.is_true => {
                                        StatementOutcome::Normal(Box::new(next))
                                    }
                                    Ok(next) => StatementOutcome::LoopTestFalse(Box::new(next)),
                                    Err(error) => StatementOutcome::RuntimeError(error),
                                };
                                paths.push(StatementExecutionPath::new(
                                    outcome,
                                    truthiness_path.facts,
                                    truthiness_path.obligations,
                                ));
                                continue;
                            }
                            let ProgramStatement::If {
                                then_branch,
                                else_branch,
                                ..
                            } = statement
                            else {
                                unreachable!("condition statement handled above");
                            };
                            let branch = if truthiness_path.is_true {
                                then_branch
                            } else {
                                else_branch
                            };
                            // The arm is a scope: what it declares stops
                            // existing however control leaves it.
                            let declared = scope_declared_names(branch);
                            paths.extend(paths_after_scope_exit(
                                execute_statement_paths_with_prefix(
                                    &branch_state,
                                    branch,
                                    assumptions,
                                    execution_context,
                                    &truthiness_path.facts,
                                    &truthiness_path.obligations,
                                    &empty_checked_borrow_evidence_sequence(),
                                    budget,
                                    judgment,
                                )?,
                                &declared,
                                assumptions,
                            ));
                        }
                    }
                    ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                        paths.push(StatementExecutionPath::new(
                            StatementOutcome::UndefinedBehavior(undefined_behavior),
                            facts,
                            obligations,
                        ))
                    }
                    ExpressionOutcome::RuntimeError(error) => {
                        paths.push(StatementExecutionPath::new(
                            StatementOutcome::RuntimeError(error),
                            facts,
                            obligations,
                        ))
                    }
                }
            }
            if matches!(statement, ProgramStatement::LoopTest { .. })
                && let Some(helper) = &budget.inline_call_name
                && paths
                    .iter()
                    .any(|path| matches!(path.outcome, StatementOutcome::Normal(_)))
                && paths
                    .iter()
                    .any(|path| matches!(path.outcome, StatementOutcome::LoopTestFalse(_)))
            {
                vec![StatementExecutionPath::new(
                    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(format!(
                        "inline helper `{helper}`: loop guard cannot be decided at the call site; give the helper a Click contract with a checked loop proof"
                    ))),
                    Vec::new().into(),
                    Vec::new(),
                )]
            } else {
                paths
            }
        }
        ProgramStatement::Loop {
            test: loop_test,
            update,
            invariant,
            invariant_checks: _,
            effect_checks: _,
            resource_specs: _,
            ranking_measures: _,
            structural_measure: _,
            body,
            ..
        } => {
            // The one judgment-specific step: verification takes an
            // annotated loop, or one an environment rule covers, as its
            // checked abstraction. Execution, and verification of a loop
            // with neither, unrolls it.
            let abstracted = match judgment {
                StatementJudgment::Verifies(variables) => {
                    crate::kernel::loops::abstract_loop_paths(
                        state,
                        statement,
                        assumptions,
                        execution_context,
                        budget,
                        variables,
                    )?
                }
                StatementJudgment::Executes => None,
            };
            match abstracted {
                Some(paths) => paths,
                None => execute_program_loop_paths(
                    state,
                    invariant,
                    body,
                    update.as_deref(),
                    loop_test,
                    assumptions,
                    execution_context,
                    budget,
                    judgment,
                )?,
            }
        }
        ProgramStatement::Switch { expression, cases } => execute_program_switch_paths(
            state,
            expression,
            cases,
            assumptions,
            execution_context,
            budget,
            judgment,
        )?,
    };
    // A statement's steps come just before it, and each result ends with
    // the statement that reads it: none is left at a loop head or a join. A
    // separation check of a store's address leaves them for that store.
    let mut paths = paths;
    if state.step_results.is_some() && !matches!(statement, ProgramStatement::AssertSeparate { .. })
    {
        let read = step_results_read(statement);
        if !read.is_empty() {
            for path in &mut paths {
                if let Some(state) = path.outcome.state_mut() {
                    state.end_step_results(&read);
                }
            }
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// `state` past a condition that read its call results, which end with it.
pub(in crate::kernel) fn without_read_step_results(
    mut state: ExecutionState,
    condition: &ProgramExpression,
) -> ExecutionState {
    if state.step_results.is_some() {
        let mut read = Vec::new();
        condition.collect_step_results_read(&mut read);
        state.end_step_results(&read);
    }
    state
}

/// The steps whose results `statement` itself reads.
fn step_results_read(statement: &ProgramStatement) -> Vec<u32> {
    let mut expressions = Vec::new();
    super::undefined_site::statement_expressions(statement, &mut expressions);
    let mut read = Vec::new();
    for (expression, _) in expressions {
        expression.collect_step_results_read(&mut read);
    }
    read
}

struct SwitchSelector {
    format: MachineIntegerType,
    root: KernelTerm,
}

impl SwitchSelector {
    fn evaluate_paths(
        state: &ExecutionState,
        expression: &ProgramExpression,
        assumptions: &PureFactContext,
        budget: &mut ExecutionBudget,
    ) -> ExecutionResult<impl Iterator<Item = ExpressionPath<Option<Self>>> + use<>> {
        Ok(
            evaluate_expression_value_paths(state, expression, assumptions, budget)?
                .into_iter()
                .map(|path| path.map_value(Self::promote)),
        )
    }

    /// C promotes narrower integers and Bool to int, and keeps unsigned int unsigned.
    fn promote(value: ExecutionValue) -> Option<Self> {
        use MachineIntegerType as T;
        let format = match value.program_type() {
            ProgramType::UInt32 => T::UInt32,
            ProgramType::Int32
            | ProgramType::Int8
            | ProgramType::UInt8
            | ProgramType::Int16
            | ProgramType::UInt16
            | ProgramType::Bool => T::Int32,
            _ => return None,
        };
        let root = if let Some((source, operand)) = value.written_machine() {
            let root = KernelTerm::retained_machine_operand(source, operand);
            let root = match root.node() {
                KernelTermNode::Match(matched) => {
                    crate::kernel::proof::term_rewrite::TermRewrite::reduce_constructor_match(
                        matched,
                    )
                    .unwrap_or(root)
                }
                _ => root,
            };
            if source == format {
                root
            } else {
                root.promote_narrow_to_int32(source)
            }
        } else if let Some(guard) = value.boolean() {
            KernelTerm::boolean_cast(format, guard)
        } else {
            // A raw Bool or a pointer-derived integer can be supplied as a descriptor.
            let native = value
                .native_payload()
                .or_else(|| value.shared()?.written_program_argument())?;
            promote_program_path_root(native, format)?
        };
        Some(Self { format, root })
    }

    fn case_condition(&self, label: u32) -> StoredConditionTerm {
        // A negative label keeps its 32-bit pattern under unsigned promotion.
        let label = KernelTerm::written_machine_literal(self.format, u128::from(label));
        StoredConditionTerm::machine_compare_views(
            self.format,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&self.root),
                MachineOperandView::Shared(&label),
            ],
        )
    }
}

fn execute_program_switch_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    cases: &[SwitchCase],
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    // A `switch` body is one scope: cases fall through into each other, so a
    // declaration in one case is in scope in the next and stops existing only
    // where control leaves the switch.
    let mut declared = Vec::new();
    for case in cases {
        collect_scope_declared_names(&case.body, &mut declared);
    }
    let mut paths = Vec::new();
    for selector_path in SwitchSelector::evaluate_paths(state, expression, assumptions, budget)? {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = selector_path;
        match outcome {
            ExpressionOutcome::Value(Some(selector)) => {
                paths.extend(execute_program_switch_dispatch_paths(
                    state,
                    &selector,
                    cases,
                    0,
                    facts,
                    obligations,
                    assumptions,
                    execution_context,
                    budget,
                    judgment,
                )?);
            }
            ExpressionOutcome::Value(None) => paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts,
                obligations,
            )),
            ExpressionOutcome::UndefinedBehavior(error) => paths.push(StatementExecutionPath::new(
                StatementOutcome::UndefinedBehavior(error),
                facts,
                obligations,
            )),
            ExpressionOutcome::RuntimeError(error) => paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(error),
                facts,
                obligations,
            )),
        }
    }
    Ok(paths_after_scope_exit(paths, &declared, assumptions))
}

fn execute_program_switch_dispatch_paths(
    state: &ExecutionState,
    selector: &SwitchSelector,
    cases: &[SwitchCase],
    case_index: usize,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    if case_index == cases.len() {
        let default_index = cases.iter().position(|case| case.value.is_none());
        return match default_index {
            Some(default_index) => execute_program_switch_suffix_paths(
                state,
                cases,
                default_index,
                facts,
                obligations,
                assumptions,
                execution_context,
                budget,
                judgment,
            ),
            None => Ok(vec![StatementExecutionPath::new(
                StatementOutcome::Normal(Box::new(state.clone())),
                facts,
                obligations,
            )]),
        };
    }

    let case = &cases[case_index];
    let Some(value) = case.value else {
        return execute_program_switch_dispatch_paths(
            state,
            selector,
            cases,
            case_index + 1,
            facts,
            obligations,
            assumptions,
            execution_context,
            budget,
            judgment,
        );
    };
    let condition = selector.case_condition(value);
    let mut paths = Vec::new();
    for condition_path in
        condition_as_program_int32_paths(condition, facts, obligations, assumptions)
    {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = condition_path;
        let ExpressionOutcome::Value(ProgramValue::Int32(result)) = outcome else {
            unreachable!("switch case conditions produce promoted int32 values");
        };
        if MachineOperandView::Shared(result.operand_root()).word32_constant() == Some(1) {
            paths.extend(execute_program_switch_suffix_paths(
                state,
                cases,
                case_index,
                facts,
                obligations,
                assumptions,
                execution_context,
                budget,
                judgment,
            )?);
        } else {
            paths.extend(execute_program_switch_dispatch_paths(
                state,
                selector,
                cases,
                case_index + 1,
                facts,
                obligations,
                assumptions,
                execution_context,
                budget,
                judgment,
            )?);
        }
    }
    Ok(paths)
}

fn execute_program_switch_suffix_paths(
    state: &ExecutionState,
    cases: &[SwitchCase],
    case_index: usize,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    if case_index == cases.len() {
        return Ok(vec![StatementExecutionPath::new(
            StatementOutcome::Normal(Box::new(state.clone())),
            facts,
            obligations,
        )]);
    }
    let case_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
    let mut paths = Vec::new();
    for case_path in execute_statement_paths(
        state,
        &cases[case_index].body,
        &case_assumptions,
        execution_context,
        budget,
        judgment,
    )? {
        let Some((case_facts, case_obligations)) = merge_execution_pure_facts_and_obligations(
            &facts,
            &obligations,
            &case_path.facts,
            &case_path.obligations,
            assumptions,
        ) else {
            continue;
        };
        match case_path.outcome {
            StatementOutcome::Normal(next_state) => {
                paths.extend(execute_program_switch_suffix_paths(
                    &next_state,
                    cases,
                    case_index + 1,
                    case_facts,
                    case_obligations,
                    assumptions,
                    execution_context,
                    budget,
                    judgment,
                )?)
            }
            StatementOutcome::Break(next_state) => paths.push(StatementExecutionPath::new(
                StatementOutcome::Normal(next_state),
                case_facts,
                case_obligations,
            )),
            outcome @ (StatementOutcome::LoopTestFalse(_)
            | StatementOutcome::Continue(_)
            | StatementOutcome::Jump { .. }
            | StatementOutcome::Return { .. }
            | StatementOutcome::Throw { .. }
            | StatementOutcome::VerificationDiverges
            | StatementOutcome::UndefinedBehavior(_)
            | StatementOutcome::RuntimeError(_)) => paths.push(StatementExecutionPath::new(
                outcome,
                case_facts,
                case_obligations,
            )),
        }
    }
    Ok(paths)
}

pub(in crate::kernel) fn execute_program_assert_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    label: Option<&str>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let retain = retains_written_statement_domains(assumptions);
    let conditions = {
        let _boolean = retain.then(super::ConditionValueScope::enter);
        evaluate_retained_condition_paths(state, condition, assumptions, budget)?
    };
    let mut paths = Vec::new();
    for condition_path in conditions {
        let ExecutionValuePath {
            outcome,
            facts,
            obligations,
        } = condition_path;
        match outcome {
            ExpressionOutcome::Value(value) => {
                if retain && let Some(truth) = retained_program_nonzero_test(&value) {
                    let mut obligations = obligations;
                    let boolean =
                        KernelTerm::boolean_cast(MachineIntegerType::Int32, truth.kernel_operand());
                    let equality = StoredConditionTerm::word32_compare_views(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [
                            MachineOperandView::Shared(&boolean),
                            MachineOperandView::Shared(&super::operators::int32_literal(1)),
                        ],
                    );
                    obligations.push(
                        assertion_proposition_obligation(
                            Proposition::condition_is(equality, true),
                            label,
                        )
                        .with_statement_entry_required(true),
                    );
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::Normal(Box::new(state.clone())),
                        facts,
                        obligations,
                    ));
                    continue;
                }
                let assertion_obligation = assertion_truthiness_obligation(&value, label);
                for truthiness_path in
                    retained_program_truthiness_paths(value, facts, obligations, assumptions)
                {
                    let mut obligations = truthiness_path.obligations;
                    if !truthiness_path.is_true {
                        obligations.push(assertion_obligation.clone());
                    }
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::Normal(Box::new(state.clone())),
                        truthiness_path.facts,
                        obligations,
                    ));
                }
            }
            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(StatementExecutionPath::new(
                    StatementOutcome::UndefinedBehavior(undefined_behavior),
                    facts,
                    obligations,
                ))
            }
            ExpressionOutcome::RuntimeError(error) => paths.push(StatementExecutionPath::new(
                StatementOutcome::RuntimeError(error),
                facts,
                obligations,
            )),
        }
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn assertion_truthiness_obligation(value: &ExecutionValue, label: Option<&str>) -> ProofObligation {
    assertion_proposition_obligation(
        Proposition::Equal(
            Term::ProgramValue(value.clone().into()),
            Term::ProgramValue(int32(1).into()),
        ),
        label,
    )
}

fn execute_assert_exact_equal(
    state: &ExecutionState,
    operands: [&ProgramExpression; 2],
    label: Option<&str>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    execute_operand_assertion(state, operands, assumptions, budget, |values| {
        let equality = values[0]
            .float()?
            .exact_equality(values[1].float()?, true)?;
        Some(assertion_proposition_obligation(equality, label))
    })
}

fn execute_assert_separate(
    state: &ExecutionState,
    addresses: [&ProgramExpression; 2],
    access_types: [ProgramType; 2],
    label: &str,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    execute_operand_assertion(state, addresses, assumptions, budget, |values| {
        let range = |index: usize| {
            let pointer = values[index].pointer()?;
            Some(Box::new(Resource::Memory(MemoryRange::access_through(
                pointer,
                access_types[index],
            ))))
        };
        Some(assertion_proposition_obligation(
            Proposition::ResourceSeparate {
                left: range(0)?,
                right: range(1)?,
            },
            Some(label),
        ))
    })
}

/// Evaluates two operands and requires what `assertion` says of their values;
/// `None` is a type mismatch.
fn execute_operand_assertion(
    state: &ExecutionState,
    operands: [&ProgramExpression; 2],
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    assertion: impl Fn(&[ExecutionValue]) -> Option<ProofObligation>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let paths = super::super::functions::evaluate_retained_program_arguments_paths(
        state,
        operands,
        assumptions,
        budget,
        None,
    )?;
    Ok(paths
        .into_iter()
        .map(
            |ArgumentsPath {
                 values,
                 outcome,
                 facts,
                 mut obligations,
             }| {
                let outcome = match outcome {
                    Some(FunctionOutcome::Throw { value, state }) => {
                        StatementOutcome::Throw { value, state }
                    }
                    Some(FunctionOutcome::UndefinedBehavior(error)) => {
                        StatementOutcome::UndefinedBehavior(error)
                    }
                    Some(FunctionOutcome::RuntimeError(error)) => {
                        StatementOutcome::RuntimeError(error)
                    }
                    Some(FunctionOutcome::VerificationDiverges) => {
                        StatementOutcome::VerificationDiverges
                    }
                    Some(FunctionOutcome::Return { .. }) => {
                        unreachable!("evaluating an operand does not return from its function")
                    }
                    None => match assertion(&values) {
                        Some(obligation) => {
                            obligations.push(obligation.with_statement_entry_required(true));
                            StatementOutcome::Normal(Box::new(state.clone()))
                        }
                        None => StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    },
                };
                StatementExecutionPath::new(outcome, facts, obligations)
            },
        )
        .collect())
}

fn assertion_proposition_obligation(
    proposition: Proposition,
    label: Option<&str>,
) -> ProofObligation {
    let obligation = ProofObligation::verification_condition(proposition).with_assertion_failure();
    match label {
        Some(label) => obligation.with_context(label),
        None => obligation,
    }
}

/// One iteration's shared phases. The pre-test is outside the body scope:
/// a false pre-test never retires declarations in a body it did not enter.
pub(in crate::kernel) fn execute_loop_iteration_paths(
    state: &ExecutionState,
    start: crate::kernel::LoopEntryPhase,
    body: &ProgramStatement,
    update: Option<&ProgramStatement>,
    test: &LoopTestRegion,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    prefix_facts: &(impl ExecutionFactSource + ?Sized),
    prefix_obligations: &[ProofObligation],
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let entries = if start == crate::kernel::LoopEntryPhase::Test {
        execute_statement_paths_with_prefix(
            state,
            &test.statement,
            assumptions,
            execution_context,
            prefix_facts,
            prefix_obligations,
            &empty_checked_borrow_evidence_sequence(),
            budget,
            judgment,
        )?
    } else {
        vec![StatementExecutionPath::new(
            StatementOutcome::Normal(Box::new(state.clone())),
            prefix_facts.persistent_facts(),
            prefix_obligations.to_vec(),
        )]
    };
    let declared = scope_declared_names(body);
    let mut paths = Vec::new();
    for entry in entries {
        if let StatementOutcome::Normal(state) = entry.outcome {
            paths.extend(paths_after_scope_exit(
                execute_statement_paths_with_prefix(
                    &state,
                    body,
                    assumptions,
                    execution_context,
                    &entry.facts,
                    &entry.obligations,
                    &entry.borrow_evidence,
                    budget,
                    judgment,
                )?,
                &declared,
                assumptions,
            ));
        } else {
            paths.push(entry);
        }
    }
    let continuation = program_loop_continuation(update, Some(test));
    paths_after_loop_update(
        paths,
        continuation.as_deref(),
        assumptions,
        execution_context,
        budget,
        judgment,
    )
}

pub(in crate::kernel) fn execute_program_loop_paths(
    state: &ExecutionState,
    invariant: &[Proposition],
    body: &ProgramStatement,
    update: Option<&ProgramStatement>,
    test: &LoopTestRegion,
    assumptions: &PureFactContext,
    execution_context: ExecutionContext<'_>,
    budget: &mut ExecutionBudget,
    judgment: &mut StatementJudgment<'_, '_>,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    struct PendingLoopPath {
        state: ExecutionState,
        facts: ExecutionFacts,
        obligations: Vec<ProofObligation>,
    }

    let mut pending = vec![PendingLoopPath {
        state: state.clone(),
        facts: Vec::new().into(),
        obligations: Vec::new(),
    }];
    let mut paths = Vec::new();

    while let Some(PendingLoopPath {
        state: current_state,
        facts: accumulated_facts,
        obligations: accumulated_obligations,
    }) = pending.pop()
    {
        budget.consume_loop_unroll()?;
        let current_assumptions = assumptions_with_path_context(
            assumptions,
            &accumulated_facts,
            &accumulated_obligations,
        );
        let mut base_obligations = Vec::new();
        let mut invariant_is_inconsistent = false;
        for proposition in invariant {
            if add_proof_obligation(
                &mut base_obligations,
                &current_assumptions,
                proposition.clone(),
            )
            .is_none()
            {
                invariant_is_inconsistent = true;
                break;
            }
        }
        if invariant_is_inconsistent {
            continue;
        }
        let loop_assumptions = assumptions_with_propositions(&current_assumptions, invariant);

        for body_path in execute_loop_iteration_paths(
            &current_state,
            test.entry_phase(),
            body,
            update,
            test,
            &loop_assumptions,
            execution_context,
            &[],
            &[],
            budget,
            judgment,
        )? {
            let Some((step_facts, step_obligations)) = merge_execution_pure_facts_and_obligations(
                &[],
                &base_obligations,
                &body_path.facts,
                &body_path.obligations,
                &current_assumptions,
            ) else {
                continue;
            };
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                &accumulated_facts,
                &accumulated_obligations,
                &step_facts,
                &step_obligations,
                assumptions,
            ) else {
                continue;
            };
            match body_path.outcome {
                StatementOutcome::Normal(next_state) | StatementOutcome::Continue(next_state) => {
                    pending.push(PendingLoopPath {
                        state: *next_state,
                        facts,
                        obligations,
                    });
                }
                StatementOutcome::LoopTestFalse(next_state)
                | StatementOutcome::Break(next_state) => {
                    paths.push(StatementExecutionPath::new(
                        StatementOutcome::Normal(next_state),
                        facts,
                        obligations,
                    ));
                }
                outcome => paths.push(StatementExecutionPath::new(outcome, facts, obligations)),
            }
        }
        budget.check_path_width(paths.len().saturating_add(pending.len()))?;
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// Mints the block identity for one execution of a local declaration.
///
/// Soundness. Around seventy kernel sites read `a.block == b.block` as "the
/// same object", so each execution of a declaration must get a block that no
/// other automatic object in this memory has, live or ended. Two things can
/// hand out the bare `local:<name>` spelling twice:
///
/// * this frame re-entering the declaration — a loop, or an inner scope that
///   shadows the name — which the locals map sees, and which ends the old
///   object's lifetime before taking the next generation; and
/// * a *called* frame, which executes on the caller's memory with its own
///   locals map and so cannot see the caller's objects at all. Its `buf` and
///   the caller's `buf` would be one block, one size and one cell map. That
///   is why a called frame is generational unconditionally: the caller's
///   object may not even be visible in memory, as for a value-only parameter
///   whose pseudo-slot borrows the `local:<name>` spelling while owning no
///   block of its own.
///
/// The generation counter is path state threaded through calls and returns,
/// so it hands out each generation once. The mint checks that against memory
/// regardless, because this is the place the uniqueness invariant is
/// established rather than assumed.
fn local_declaration_pointer(
    state: &mut ExecutionState,
    name: &BindingName,
    assumptions: &PureFactContext,
) -> Result<Address, RuntimeError> {
    state.locals.hide_ended_scopes_at_declaration(name);
    let previous = state.locals.slot(name).cloned();
    if let Some(previous) = previous
        && previous.base.is_local_block()
    {
        if let Some(error) =
            crate::kernel::mutexes::automatic_storage_refusal(state, name, &previous.base)
        {
            return Err(error);
        }
        let old_range = state
            .memory()
            .automatic_owner_range(&previous)
            .unwrap_or_else(|| {
                MemoryRange::from_bound_operands(
                    previous.clone(),
                    0u32.into(),
                    crate::kernel::StoredMachineTerm::variable(
                        crate::kernel::MachineIntegerType::Int32,
                        Variable(u64::MAX),
                    ),
                    1,
                    crate::kernel::RangeIndexKind::Int32,
                )
            });
        if let Some(error) = state.automatic_storage_borrow_refusal(&previous.base) {
            return Err(error);
        }
        retire_automatic_storage_owner(state, name, &old_range, assumptions)?;
        state.stage_memory(state.memory().without_local_block(&previous.base));
        return Ok(fresh_local_object_identity(state, name));
    }
    let unnumbered = SymbolicMemory::local_pointer(name);
    if state.enclosing_frame_holds_locals()
        || state.memory().local_block_is_occupied(&unnumbered.base)
    {
        return Ok(fresh_local_object_identity(state, name));
    }
    Ok(unnumbered)
}

/// Construction authority belongs to the automatic object being retired.
/// Consume its complete byte owner through the indexed supplier frontier; the
/// owner may be held under another name that `assumptions` equate with it.
/// An owner that is not held was folded into a resource, spent on a protocol
/// right, or given away, and whatever holds it would outlive the storage, so
/// the object cannot be retired. A flag whose two rights are both still held
/// is shared with nobody, and its storage is taken back for them.
/// Live borrows and protocol reservations must be checked before calling this.
pub(in crate::kernel) fn retire_automatic_storage_owner(
    state: &mut ExecutionState,
    local: &dyn std::fmt::Display,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Result<(), RuntimeError> {
    let owner = ResourceFact::own_memory(range.clone());
    let resources = if state.resources.exact_count(&owner) != 0 {
        state
            .resources
            .clone()
            .without_fact_delaying_normalization(&owner, assumptions)
    } else {
        state
            .resources
            .clone()
            .without_fact_incrementally(&owner, assumptions)
    };
    let resources = resources.or_else(|| {
        crate::kernel::publication::with_unshared_flag_storage(
            &state.resources,
            &range.base().base,
        )?
        .without_fact_incrementally(&owner, assumptions)
    });
    let Some(resources) = resources else {
        return Err(RuntimeError::AutomaticStorageOwnerMissing {
            local: local.to_string(),
        });
    };
    // Retirements can run consecutively in the same scope. The next
    // local may need address equality to find its remaining owner.
    resources.publish_memory_changes_from(&state.resources, assumptions);
    state.resources = resources;
    Ok(())
}

/// Takes the next unused generation of `name`'s automatic object.
///
/// Refuses to hand back an identity this memory has already given out. The
/// counter is monotone and every generation it hands out is declared, so the
/// first candidate is free; checking it is what makes the uniqueness
/// invariant enforced at the one place it is created.
fn fresh_local_object_identity(state: &mut ExecutionState, name: &BindingName) -> Address {
    loop {
        let lifetime = state.next_local_lifetime();
        assert!(
            lifetime != u64::MAX,
            "ran out of automatic-object generations for `{name}`"
        );
        *state = state
            .clone()
            .with_next_local_lifetime(lifetime.saturating_add(1));
        let pointer = SymbolicMemory::local_lifetime_pointer(lifetime, name);
        if !state.memory().local_block_is_occupied(&pointer.base) {
            return pointer;
        }
        debug_assert!(
            false,
            "generation {lifetime} of `{name}` was minted twice; \
             an automatic object would share a block with another one"
        );
    }
}

/// The declaration, rather than a later memory claim or address lookup, is
/// the trusted creation event for an automatic object.
fn note_declared_population_storage(
    mut state: ExecutionState,
    name: &BindingName,
) -> ExecutionState {
    if let Some(slot) = state.locals.slot(name).cloned()
        && slot.base.is_local_block()
        && state.memory().has_block(&slot.base)
    {
        state.record_population_storage_creation(slot.base.clone());
    }
    state
}

/// Zero-fills the automatic array `name` that was just declared, as its
/// initializer does before the elements it writes are stored: C
/// zero-initializes every element and field the initializer does not name
/// (C11 6.7.9p21). Each zero cell of an element holds the zero initializer
/// coerced to the cell's type exactly as its typed store would coerce it,
/// and holds it in every element, so the cells are one constant run each
/// over the fresh block: the declaration costs the element's cells, not the
/// array's length. Where the memory refuses runs the cells are stored one by
/// one, which leaves the same cells.
/// Ends the atomic region a path's state is in: its staged memory steps
/// move it to the region's one new point ([`ExecutionState::complete_staged_memory`]).
fn complete_staged_path(path: &mut StatementExecutionPath) {
    if let Some(state) = path.outcome.state_mut() {
        state.complete_staged_memory();
    }
}

fn zero_fill_declared_array(
    mut state: ExecutionState,
    name: &BindingName,
    zero_fill: &ZeroFill,
) -> Result<ExecutionState, RuntimeError> {
    let slot = state
        .locals
        .slot(name)
        .cloned()
        .filter(|slot| slot.base.is_local_block() && state.memory().has_block(&slot.base))
        .ok_or(RuntimeError::TypeMismatch)?;
    let object_bytes = zero_fill
        .stride
        .checked_mul(zero_fill.count)
        .ok_or(RuntimeError::TypeMismatch)?;
    if state
        .memory()
        .block_allocation_size(&slot.base)
        .and_then(AllocationSize::constant_bytes)
        != Some(object_bytes)
    {
        return Err(RuntimeError::TypeMismatch);
    }
    let mut runs = Vec::with_capacity(zero_fill.cells.len());
    let mut element_end = 0u32;
    for cell in zero_fill.cells.iter() {
        crate::instrumentation::record_deterministic_work(1);
        let mut obligations = Vec::new();
        let value = crate::kernel::eval::coerce_program_value_to_type(
            cell.zero.old_form().clone(),
            cell.value_type,
            &mut obligations,
            &PureFactContext::new(),
        )
        .filter(|_| obligations.is_empty())
        .ok_or(RuntimeError::TypeMismatch)?;
        // The cells of one element are ascending and disjoint, and lie in it.
        let end = cell
            .offset
            .checked_add(value.byte_width())
            .filter(|end| cell.offset >= element_end && *end <= zero_fill.stride)
            .ok_or(RuntimeError::TypeMismatch)?;
        element_end = end;
        runs.push(ConstantRun {
            offset: cell.offset,
            stride: zero_fill.stride,
            count: zero_fill.count,
            value,
        });
    }
    let memory = match state.memory().clone().with_constant_runs(&slot, &runs) {
        Ok(filled) => filled,
        Err(mut memory) => {
            for run in &runs {
                for index in 0..run.count {
                    crate::instrumentation::record_deterministic_work(1);
                    let offset = index
                        .checked_mul(run.stride)
                        .and_then(|offset| offset.checked_add(run.offset))
                        .ok_or(RuntimeError::TypeMismatch)?;
                    memory = memory.store(slot.offset_by_bytes(offset), run.value.clone());
                }
            }
            memory
        }
    };
    // The initializer writes every byte of the object, so they stay
    // initialized once the zero cells' values are forgotten: a run dropped
    // as a whole by a loop havoc or a store the facts cannot place then
    // costs one covering query, not its slots.
    state.stage_memory(memory.with_initialized_object(&slot, object_bytes));
    Ok(state)
}

/// A local array's frame owns its bytes, as a declared scalar's does, so the
/// function can lend them to a callee that owns its buffer, such as
/// `snprintf(tmp, sizeof(tmp), ...)`.
fn own_local_array(state: &mut ExecutionState, pointer: &Address, bytes: u32) {
    state.resources = state
        .resources
        .clone()
        .unchecked_with_fact(ResourceFact::own_memory(MemoryRange::object(
            pointer.clone(),
            crate::kernel::LayoutSize::Bytes(bytes),
        )));
}

pub(in crate::kernel) fn declare_local(
    state: &ExecutionState,
    declaration: &crate::kernel::BindingDeclaration,
    program_type: ProgramType,
    volatile: bool,
    pointee_volatile: bool,
    constant: bool,
    pointee_constant: bool,
    declared_class: Option<crate::kernel::effective_type::CAccessClass>,
    assumptions: &PureFactContext,
) -> Result<ExecutionState, RuntimeError> {
    let name = declaration.binding();
    let mut state = state.clone();
    let pointer = local_declaration_pointer(&mut state, name, assumptions)?;
    let (byte_width, alignment) = match (
        program_type.flat_array_parts(),
        declaration.record_element(),
    ) {
        (Some((element @ ProgramType::Struct(_), count)), Some(record))
            if record.record_type() == Some(element) =>
        {
            (
                record
                    .size_bytes()
                    .checked_mul(count)
                    .ok_or(RuntimeError::TypeMismatch)?,
                record.alignment_bytes(),
            )
        }
        (Some((ProgramType::Struct(_) | ProgramType::Union(_), _)), _) | (_, Some(_)) => {
            return Err(RuntimeError::TypeMismatch);
        }
        _ => (program_type.byte_width(), program_type.abi_alignment()),
    };
    register_block_alignment(&pointer.base, alignment);
    if matches!(program_type, ProgramType::Array(..)) {
        state.stage_memory(state.memory().clone().with_classed_block(
            pointer.base.clone(),
            declared_class,
            byte_width,
        ));
        own_local_array(&mut state, &pointer, byte_width);
        state.locals.set_array_object_at_with_constant(
            name.clone(),
            program_type,
            pointer,
            constant,
        );
        return Ok(state);
    }
    state.stage_memory(state.memory().clone().with_classed_scalar_block(
        pointer.base.clone(),
        byte_width,
        program_type,
        declared_class,
    ));
    state.resources =
        state
            .resources
            .clone()
            .unchecked_with_fact(ResourceFact::own_automatic_scalar(
                pointer.clone(),
                program_type,
            ));
    state.locals.set_uninitialized_with_all_qualifiers(
        name.clone(),
        program_type,
        pointer,
        volatile,
        pointee_volatile,
        constant,
        pointee_constant,
    );
    Ok(state)
}

pub(in crate::kernel) fn declare_aggregate_local(
    state: &ExecutionState,
    name: &BindingName,
    layout: &AggregateLayout,
    declared_class: Option<crate::kernel::effective_type::CAccessClass>,
    assumptions: &PureFactContext,
) -> Result<ExecutionState, RuntimeError> {
    let mut state = state.clone();
    let pointer = local_declaration_pointer(&mut state, name, assumptions)?;
    register_block_alignment(&pointer.base, layout.alignment_bytes());
    // An object that holds one value of a library or enum type, a borrowed
    // Rust `Vec` or iterator, is a scalar of that type: a loop frame keeps
    // its owner as it keeps any automatic scalar's.
    let memory = match layout.value_type() {
        Some(value_type) => state.memory().clone().with_classed_scalar_block(
            pointer.base.clone(),
            layout.size(),
            value_type,
            declared_class,
        ),
        None => state.memory().clone().with_classed_block(
            pointer.base.clone(),
            declared_class,
            layout.size(),
        ),
    };
    state.stage_memory(memory.with_opaque_values_of(&pointer, layout));
    state
        .locals
        .set_aggregate_object_at(name.clone(), layout.clone(), pointer.clone());
    // Every automatic record owns its complete storage, just like a scalar
    // local or a construction destination. A modular pointer result can name
    // this storage through a symbolic address, where implicit local access
    // alone cannot provide the caller's field-read permission.
    // An object holding one value of a type of unknown size owns that
    // value's whole object, `sizeof(T)` bytes, as each access of it reaches.
    let owned = match layout.value_type() {
        Some(value_type @ ProgramType::Parameter(parameter)) if parameter.has_abstract_size() => {
            MemoryRange::access(pointer, value_type)
        }
        _ => MemoryRange::object(pointer, layout.size()),
    };
    state.resources = state
        .resources
        .clone()
        .unchecked_with_fact(ResourceFact::own_memory(owned));
    Ok(state)
}

fn begin_aggregate_construction(
    state: &ExecutionState,
    name: &BindingName,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<ExecutionState, RuntimeError>> {
    let mut state = match declare_aggregate_local(state, name, layout, None, assumptions) {
        Ok(state) => state,
        Err(refusal) => return Ok(Err(refusal)),
    };
    let pointer = state
        .locals
        .slot(name)
        .expect("aggregate construction has a declared stack slot")
        .clone();
    for field in layout.fields() {
        // Aggregate array fields have no scalar placeholder. Their actual
        // constructor writes establish initialization before the value is live.
        if matches!(field.program_type(), ProgramType::Array(..)) {
            continue;
        }
        let variable = budget.allocate_kernel_variable()?;
        let value = crate::kernel::functions::symbolic_call_result(field.program_type(), variable);
        state.stage_memory(
            state
                .memory()
                .clone()
                .store(pointer.offset_by_layout(field.offset()), value),
        );
    }
    Ok(Ok(state))
}

/// Brings a scalar local's binding back in step with the memory a store just
/// produced.
///
/// A scalar local is held twice: as a binding, which is what reading the name
/// returns, and — once its address is taken — as the cell at its stack slot.
/// A store through a pointer only writes the cell, so the binding has to be
/// told. Which addresses count is a question about *bytes*: `&v + 1` is a
/// different address from `&v` by every address test the kernel has, and a
/// one-byte store there still overwrites the second byte of an `int64` `v`.
/// Matching the slot address exactly left that binding holding the whole old
/// value, and the next read of the name returned it as if the store had not
/// happened.
///
/// The store's byte interval is compared against the object's. A compatible
/// current cell at the slot supplies the refreshed value, including a scalar
/// reconstructed from complete byte writes. Otherwise an incompletely written
/// uninitialized object stays uninitialized; other overlaps use a symbolic
/// read of the current slot. Separate bytes leave the binding alone.
///
/// A copy of an object of abstract size has no byte count. It is apart from
/// the local only by a separation fact, and otherwise counts as overlapping.
///
/// Bounded: one slot lookup keyed by the written block, then the shared byte
/// comparison against that one object. No scan of the frame. A store through a
/// pointer value is [`refresh_locals_a_pointer_may_reach`]'s.
pub(in crate::kernel) fn refresh_scalar_local_after_memory_store(
    state: &mut ExecutionState,
    pointer: &Address,
    bytes: impl Into<crate::kernel::AccessExtent>,
    assumptions: &PureFactContext,
) {
    if !pointer.base.is_local_block() {
        // The members a state owns share no byte, so a local whose whole cell
        // is one of them keeps its value when the bytes written all lie in
        // another.
        let resources = state.resources().clone();
        let written = resources
            .owned_memory_member_covering_extent(pointer, bytes.into(), assumptions)
            .map(|(member, _)| member);
        refresh_unnamed_locals(state, pointer, assumptions, |slot, extent| {
            written.is_some_and(|written| {
                resources
                    .owned_memory_member_covering_extent(slot, extent, assumptions)
                    .is_some_and(|(member, _)| member != written)
            })
        });
        return;
    }
    let slot = pointer.with_offset(AddressOffset::constant(0));
    let Some(name) = state.locals.name_for_slot(&slot).cloned() else {
        return;
    };
    let Some(program_type) = state.locals.scalar_object_type(&name) else {
        return;
    };
    let overlap = crate::kernel::reasoning::memory_resolution::access_byte_overlap(
        pointer,
        bytes,
        &slot,
        program_type.byte_width(),
        assumptions,
    );
    if overlap == crate::kernel::reasoning::memory_resolution::AccessByteOverlap::Separate {
        return;
    }
    refresh_scalar_local_binding(state, name, slot, program_type, assumptions, false);
}

/// Brings scalar locals back in step with memory after a write through
/// `pointer`, whose block is not itself a local's.
///
/// Where the facts equate the pointer with a local's address, that local is
/// the one written. Otherwise the pointer may still hold a local's address: a
/// contract or resource can load it from a cell that nothing here has read,
/// and having no such fact does not separate the two. So every local a pointer
/// can designate is reconciled, unless its block is proven distinct from the
/// pointer's or the write kept its cached cell, which is what the binding
/// already says.
///
/// Costs one index lookup, and in the second case the locals whose address the
/// program takes, which the write's own havoc visits too.
///
/// `kept` is what the writer was not given, such as what a caller held back
/// from a call. A local whose whole cell is in it was not written.
pub(in crate::kernel) fn refresh_locals_a_pointer_may_reach(
    state: &mut ExecutionState,
    pointer: &Address,
    kept: &crate::kernel::ResourceContext,
    assumptions: &PureFactContext,
) {
    refresh_unnamed_locals(state, pointer, assumptions, |slot, extent| {
        kept.owned_memory_member_covering_extent(slot, extent, assumptions)
            .is_some()
    });
}

/// The body of [`refresh_locals_a_pointer_may_reach`]. `owned_apart` says that
/// ownership separates a local's cell, of the given extent, from the write; it
/// is asked once for each local that nothing cheaper settles.
fn refresh_unnamed_locals(
    state: &mut ExecutionState,
    pointer: &Address,
    assumptions: &PureFactContext,
    owned_apart: impl Fn(&Address, crate::kernel::AccessExtent) -> bool,
) {
    let named = assumptions.equality_graph.local_slot_alias_blocks(pointer);
    let slots = if named.is_empty() {
        if !matches!(
            pointer.base,
            AddressBase::Symbolic(_) | AddressBase::Load(_)
        ) {
            return;
        }
        let owned_apart = |slot: &Address| {
            state
                .locals
                .name_for_slot(slot)
                .and_then(|name| state.locals.scalar_object_type(name))
                .is_some_and(|program_type| {
                    owned_apart(slot, crate::kernel::AccessExtent::of_type(program_type))
                })
        };
        state
            .locals
            .pointer_reachable_slots()
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .filter(|slot| {
                state.memory().known_value(slot).is_none()
                    && !pointer.base.proven_distinct(&slot.base)
                    && !owned_apart(slot)
            })
            .cloned()
            .collect::<Vec<_>>()
    } else {
        named
            .into_iter()
            .map(|block| Address::new(block, AddressOffset::constant(0)))
            .collect()
    };
    for slot in slots {
        refresh_scalar_local_from_memory(state, &slot, assumptions);
    }
}

/// Reconcile one address-backed scalar after a checked call effect. SymbolicMemory
/// decides its current value and initialization; a postcondition is not a store.
pub(in crate::kernel) fn refresh_scalar_local_from_memory(
    state: &mut ExecutionState,
    slot: &Address,
    assumptions: &PureFactContext,
) {
    let Some(name) = state.locals.name_for_slot(slot).cloned() else {
        return;
    };
    let Some(program_type) = state.locals.scalar_object_type(&name) else {
        return;
    };
    refresh_scalar_local_binding(state, name, slot.clone(), program_type, assumptions, true);
}

#[test]
fn registered_wide_call_refresh_keeps_the_call_output_in_the_local() {
    for ty in [ProgramType::UInt64, ProgramType::Int64] {
        check_registered_wide_call_refresh(ty);
    }
}

#[cfg(test)]
fn check_registered_wide_call_refresh(ty: ProgramType) {
    let _session = crate::kernel::VerificationSession::enter();
    let name = "registered_output";
    let cell = SymbolicMemory::local_pointer(name);
    let kind = LoadKind::Bits64;
    let start = ExecutionState::new().begin_function_entry_memory();
    let declared = start
        .clone()
        .with_memory(
            start
                .memory()
                .clone()
                .with_declared_scalar_block(cell.base.clone(), 8, ty),
        );
    let mut output = declared.clone().with_memory(
        declared
            .memory()
            .clone()
            .with_initialized_call_output(&cell, 8),
    );
    output.locals.set_uninitialized_with_all_qualifiers(
        name,
        ty,
        cell.clone(),
        false,
        false,
        false,
        false,
    );
    let selected = output
        .program_point()
        .call_output_integer_version(&cell, kind)
        .expect("indexed call output");
    let exports = KernelTermExport::machine_export_count();
    refresh_scalar_local_from_memory(&mut output, &cell, &PureFactContext::new());
    let Some(LocalBinding::Object {
        value,
        program_type,
        ..
    }) = output.locals.binding(name)
    else {
        panic!("initialized local");
    };
    assert_eq!(*program_type, ty);
    let root = match &**value {
        ExecutionValue::Native(ProgramValue::UInt64(word)) if ty == ProgramType::UInt64 => {
            word.operand_root()
        }
        ExecutionValue::Shared(root) => root,
        _ => panic!("retained local word"),
    };
    // UInt64 is the typed descriptor; Int64 still carries its written slot.
    let read = root
        .owned_integer_read()
        .expect("registered read producer")
        .into_owned();
    let (point, address, actual_kind) = read.written_read_parts();
    assert!(point.written_read_key() == selected.written_read_key());
    assert_eq!((address, actual_kind), (&cell, kind));
    assert_eq!(
        super::memory_loads::read_access_width(point, address, kind),
        Some(8)
    );
    if ty == ProgramType::Int64 {
        let name = BindingName::from(name);
        let descriptor = read.producer(MachineIntegerType::Int64);
        let recorded =
            crate::kernel::recorded_integer_of(MachineOperandView::Shared(root)).unwrap();
        assert!(output.locals.holds_integer(&name, recorded));
        assert_eq!(
            output
                .locals
                .names_holding_operand(root)
                .collect::<Vec<_>>(),
            [&name],
        );
        assert_eq!(
            output
                .locals
                .names_holding_kernel_integer(&descriptor)
                .collect::<Vec<_>>(),
            [&name],
        );
    }
    match root.integer_read_form() {
        Some(crate::kernel::IntegerReadForm::Slot(_, cached)) => assert!(cached.get().is_none()),
        _ => assert!(!root.has_cached_machine_leaf()),
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

fn refresh_scalar_local_binding(
    state: &mut ExecutionState,
    name: BindingName,
    slot: Address,
    program_type: ProgramType,
    assumptions: &PureFactContext,
    after_call: bool,
) {
    // A store through a pointer to the other signedness of the object's
    // width wrote the same bits; the local reads them in its own type.
    let current = state
        .memory()
        .known_value(&slot)
        .and_then(|value| program_type.read_cell(&value));
    let (object_volatile, object_pointee_volatile, object_pointee_constant) =
        match state.locals.binding(&name) {
            Some(LocalBinding::Object {
                volatile,
                pointee_volatile,
                pointee_constant,
                ..
            })
            | Some(LocalBinding::UninitializedObject {
                volatile,
                pointee_volatile,
                pointee_constant,
                ..
            }) => (*volatile, *pointee_volatile, *pointee_constant),
            _ => (false, false, false),
        };
    let refreshed = if current.is_some() {
        current
    } else if !state.memory().has_initialized_bytes_under(
        &slot,
        program_type.byte_width(),
        assumptions,
    ) {
        // A byte write cannot turn a partially initialized scalar binding
        // into an unconstrained typed value, and a representation copy from
        // unwritten bytes takes an earlier value's initialization away. The
        // memory's record decides, not what the binding held before.
        None
    } else if after_call
        && !object_volatile
        && let Some(format) = MachineIntegerType::from_program_type(program_type)
        && let Some(kind) = LoadKind::of_type(program_type)
        && let Some(version) = state
            .program_point()
            .call_output_integer_version(&slot, kind)
    {
        let read =
            super::memory_loads::select_exact_scalar_cell(&version, &slot, kind, kind.byte_width())
                .written_read(kind);
        if format == MachineIntegerType::Int64 && read.is_registered_at_format(format) {
            state.locals.set_retained_typed_with_all_qualifiers(
                name,
                ExecutionValue::Shared(KernelTerm::from_owned_machine_read(format, read)),
                program_type,
                object_volatile,
                object_pointee_volatile,
                false,
                object_pointee_constant,
            );
            return;
        }
        crate::kernel::RetainedProgramValue::from_machine_read(format, read).registered_read_value()
    } else {
        crate::kernel::eval::symbolic_load_value(&state.program_point(), &slot, program_type)
    };
    match refreshed {
        Some(refreshed) => state.locals.set_typed_with_all_qualifiers(
            name,
            refreshed,
            program_type,
            object_volatile,
            object_pointee_volatile,
            false,
            object_pointee_constant,
        ),
        // No symbolic form for this object's type: the binding must not keep
        // saying what it said before the store.
        None => state.locals.set_uninitialized_with_all_qualifiers(
            name,
            program_type,
            slot,
            object_volatile,
            object_pointee_volatile,
            false,
            object_pointee_constant,
        ),
    }
}

pub(in crate::kernel) fn sync_stack_local(
    state: &mut ExecutionState,
    name: &BindingName,
    value: &ProgramValue,
) {
    let Some(pointer) = state.locals.slot(name).cloned() else {
        return;
    };
    if state.memory().has_block(&pointer.base) {
        state.set_memory(state.memory().clone().store(pointer, value.clone()));
    }
}

/// [`sync_retained_stack_local`] as a step of the atomic region in progress,
/// which completes it.
fn stage_retained_stack_local(
    state: &mut ExecutionState,
    name: &BindingName,
    value: &ExecutionValue,
) {
    let Some(pointer) = state.locals.slot(name).cloned() else {
        return;
    };
    if state.memory().has_block(&pointer.base) {
        state.stage_memory(
            state
                .memory()
                .clone()
                .store_retained(pointer, value.clone()),
        );
    }
}

/// Keep the same retained value in a local and its memory-resident slot.
pub(in crate::kernel) fn sync_retained_stack_local(
    state: &mut ExecutionState,
    name: &BindingName,
    value: &ExecutionValue,
) {
    let Some(pointer) = state.locals.slot(name).cloned() else {
        return;
    };
    if state.memory().has_block(&pointer.base) {
        state.set_memory(
            state
                .memory()
                .clone()
                .store_retained(pointer, value.clone()),
        );
    }
}

/// A pointer value moved from a pending allocation's base to its resolved
/// block. Its subobject bounds, which names the same block, moves with it.
pub(in crate::kernel) fn rebase_resolved_allocation(
    value: &Pointer,
    base: &Address,
    resolved: &Address,
) -> Pointer {
    // An allocation's rebase respells its block in addresses only. A wide
    // pointer's count is a length, not an address in the block: it is kept,
    // as the bounds width is.
    let resolved_value = value
        .map_address_fields(|address| {
            if address == base {
                resolved.clone()
            } else if address.base == base.base
                && matches!(base.offset.view(), OffsetView::Constant(0))
            {
                resolved.with_offset(AddressOffset::add(
                    resolved.offset.clone(),
                    address.offset.clone(),
                ))
            } else {
                address.clone()
            }
        })
        .with_bounds_owner(None);
    if resolved_value.bounds().is_none() {
        resolved_value.with_root_bounds()
    } else {
        resolved_value
    }
}

#[cfg(test)]
#[path = "../../scaling_tests/kernel/eval/statements/heap_allocation.rs"]
mod heap_allocation_scaling_tests;
#[cfg(test)]
#[path = "../../scaling_tests/kernel/eval/statements/pointer_written_locals.rs"]
mod pointer_written_locals_scaling_tests;
