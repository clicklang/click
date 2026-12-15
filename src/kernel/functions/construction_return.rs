//! Exact object binding for construction returns and ordinary constructors.
use super::*;

/// Why a function's arguments could not be bound at its entry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum EntryBindingRefusal {
    /// The arguments do not bind; the caller's own message describes it.
    Unbound,
    /// A native constructor's contract does not own a field of the object
    /// it constructs, written as the contract would name it
    /// (`this->done`).
    ConstructorFieldNotOwned { field: String },
}

impl EntryBindingRefusal {
    /// The refusal for the user, for a function named `function`, when
    /// there is one more specific than the caller's own message.
    pub(crate) fn message(&self, function: &str) -> Option<String> {
        match self {
            Self::Unbound => None,
            Self::ConstructorFieldNotOwned { field } => Some(format!(
                "`{function}`'s contract does not own `{field}`; a constructor's contract owns \
                 each field of the object it constructs (`owns {field};`)"
            )),
        }
    }
}

fn valid_layout(layout: &AggregateLayout) -> bool {
    // A symbolic layout's offsets are terms the language places, valid by
    // construction.
    if let crate::kernel::LayoutSize::Of(_) = layout.size() {
        return layout.unions().is_empty();
    }
    if layout.size_bytes() == 0
        || !layout.size_bytes().is_multiple_of(layout.alignment_bytes())
        || !layout.unions().is_empty()
    {
        return false;
    }
    let mut end = 0;
    for field in layout.fields() {
        crate::instrumentation::record_deterministic_work(1);
        let ty = field.program_type();
        let scalar = ty.is_pointer()
            || matches!(
                ty,
                ProgramType::Bool
                    | ProgramType::Int8
                    | ProgramType::UInt8
                    | ProgramType::Int16
                    | ProgramType::UInt16
                    | ProgramType::Int32
                    | ProgramType::UInt32
                    | ProgramType::Int64
                    | ProgramType::UInt64
                    | ProgramType::Int128
                    | ProgramType::UInt128
                    | ProgramType::Float32
                    | ProgramType::Float64
            );
        if !scalar
            || field.offset_bytes() < end
            || !field.offset_bytes().is_multiple_of(ty.abi_alignment())
            || layout.alignment_bytes() < ty.abi_alignment()
        {
            return false;
        }
        let Some(next) = field.offset_bytes().checked_add(ty.byte_width()) else {
            return false;
        };
        if next > layout.size_bytes() {
            return false;
        }
        end = next;
    }
    true
}

fn destination<'a>(
    state: &'a ExecutionState,
    interface: &FunctionContractInterface,
) -> Option<&'a AggregateDestination> {
    let selected = state.aggregate_destination.as_deref()?;
    let layout = if let Some((_, layout)) = interface.construction_parameter() {
        if interface.aggregate_return_mode() != AggregateReturnMode::Copy
            || interface.return_type() != ProgramType::Void
            || interface.return_aggregate_layout().is_some()
        {
            return None;
        }
        layout
    } else {
        if interface.aggregate_return_mode() != AggregateReturnMode::Construction
            || !interface.return_type().is_pointer()
        {
            return None;
        }
        interface.return_aggregate_layout()?
    };
    let offset = u32::try_from(selected.pointer.offset.as_const()?).ok()?;
    let end = offset.checked_add(layout.size_bytes())?;
    let constructor = interface.construction_parameter().is_some();
    let exact_raw_object = state
        .memory()
        .heap
        .uninitialized_objects
        .get(&selected.pointer)
        == Some(&layout.size_bytes());
    let base = selected.pointer.with_offset(AddressOffset::constant(0));
    let within_raw_parent = state
        .memory()
        .heap
        .uninitialized_objects
        .get(&base)
        .is_some_and(|size| end <= *size);
    let storage_matches = match state.memory().block_allocation_size(&selected.pointer.base) {
        Some(size) => {
            let size = size.constant_bytes()?;
            if !constructor && (offset != 0 || size != layout.size_bytes()) {
                return None;
            }
            end <= size
                && (selected.pointer.base.is_local_block() || exact_raw_object || within_raw_parent)
        }
        // A constructor entry describes only its object's footprint. Its
        // containing allocation can be larger, so source proof setup supplies
        // field liveness through the contract instead of fixing a block size.
        None => constructor && (exact_raw_object || within_raw_parent),
    };
    if !interface.exceptional_signature().is_empty()
        || selected.layout != *layout
        || !valid_layout(layout)
        || !offset.is_multiple_of(layout.alignment_bytes())
        || !storage_matches
        || selected.pointer.is_in_null_block()
        || state
            .memory()
            .is_deallocated_heap_address(&selected.pointer, &PureFactContext::new())
        || state.memory().is_ended_local_address(&selected.pointer)
        || state.memory().is_read_only_block(&selected.pointer.base)
        || registered_block_alignment(&selected.pointer.base).unwrap_or(1)
            < u64::from(layout.alignment_bytes())
    {
        return None;
    }
    Some(selected)
}

pub(super) fn bind(
    caller: &ExecutionState,
    interface: &FunctionContractInterface,
    callee: &mut ExecutionState,
    borrow_obligations: Option<&mut Vec<ProofObligation>>,
) -> Result<(), EntryBindingRefusal> {
    use EntryBindingRefusal::Unbound;
    let parameter_destination;
    let selected_state = if let Some((index, layout)) = interface.construction_parameter() {
        let parameter = interface.parameters().get(index).ok_or(Unbound)?;
        if !parameter.program_type().is_pointer() || parameter.aggregate_layout().is_some() {
            return Err(Unbound);
        }
        let value = callee
            .locals
            .get(parameter.binding_name().clone())
            .and_then(|value| value.pointer())
            .ok_or(Unbound)?;
        parameter_destination = caller
            .clone()
            .with_aggregate_return_destination(value.address().clone(), layout.clone());
        &parameter_destination
    } else if interface.aggregate_return_mode() == AggregateReturnMode::Copy {
        return Ok(());
    } else {
        caller
    };
    let selected = destination(selected_state, interface).ok_or(Unbound)?;
    if interface
        .parameters()
        .iter()
        .any(|parameter| parameter.binding_name() == &CONTRACT_RESULT)
    {
        return Err(Unbound);
    }
    let assumptions = PureFactContext::new();
    // Rebinding a construction result at a proof frontier names the object
    // without writing to it. The body checks its stores, and a nested call
    // that constructs into the slot must retain the write prerequisite.
    let check_borrow_write =
        borrow_obligations.is_some() || interface.construction_parameter().is_some();
    let mut pending = Vec::new();
    let mut writable = |pointer: &Address, bytes| {
        if caller
            .resources()
            .memory_write_range(pointer, bytes, &assumptions)
            .is_none()
            || crate::kernel::eval::memory_write_storage_outcome(
                caller,
                pointer,
                bytes,
                &assumptions,
            )
            .is_some()
        {
            return false;
        }
        if !check_borrow_write {
            return true;
        }
        let Some(ledger) = caller
            .borrow_ledger()
            .filter(|ledger| ledger.has_active_memory_borrows())
        else {
            return true;
        };
        // Whole-object writes use the raw owner's byte coordinates, since
        // an aggregate stride need not have a scalar Surface type.
        let range = if interface.construction_parameter().is_some() {
            MemoryRange::new_with_element_width(
                pointer.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&1u32.into()),
                bytes,
            )
        } else if i32::try_from(bytes).is_ok() {
            MemoryRange::new_with_element_width(
                pointer.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&bytes.into()),
                1,
            )
        } else {
            MemoryRange::new_wide(
                pointer.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&bytes.into()),
                1,
            )
        };
        let Some(requirement) = ledger.memory_access_requirement(&range) else {
            return true;
        };
        pending.push(
            ProofObligation::verification_condition(requirement)
                .with_statement_entry_required(true)
                .with_context("construction destination write separation"),
        );
        true
    };
    if let Some((index, _)) = interface.construction_parameter() {
        // Native constructor contracts own fields, not padding. The body and
        // its ordinary effect/resource checks still justify every actual write.
        // A field the contract does not own is named in the refusal, since
        // the contract's author is the one who can add it.
        for field in selected.layout.fields() {
            crate::instrumentation::record_deterministic_work(1);
            let pointer = selected.pointer.offset_by_layout(field.offset());
            let bytes = field.program_type().byte_width();
            if writable(&pointer, bytes) {
                continue;
            }
            if caller
                .resources()
                .memory_write_range(&pointer, bytes, &assumptions)
                .is_some()
            {
                return Err(Unbound);
            }
            let receiver = interface.parameters().get(index).map_or_else(
                || "this".to_owned(),
                |parameter| parameter.binding_name().to_string(),
            );
            return Err(EntryBindingRefusal::ConstructorFieldNotOwned {
                field: format!("{receiver}->{}", field.name()),
            });
        }
    } else if !writable(&selected.pointer, selected.layout.size_bytes()) {
        return Err(Unbound);
    }
    // Native constructor entry reconstruction still validates its explicit
    // destination parameter without publishing obligations.
    if let Some(obligations) = borrow_obligations {
        obligations.extend(pending);
    } else if !pending.is_empty() {
        return Err(Unbound);
    }
    callee.aggregate_destination = selected_state.aggregate_destination.clone();
    if interface.construction_parameter().is_none() {
        callee.locals.set_aggregate_object_at(
            CONTRACT_RESULT,
            selected.layout.clone(),
            selected.pointer.clone(),
        );
    }
    Ok(())
}

pub(super) fn complete(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
    value: ProgramValue,
) -> Result<ProgramValue, AggregateReturnRefusal> {
    let selected = destination(state, interface).ok_or(AggregateReturnRefusal::InvalidValue)?;
    let ProgramValue::Pointer(pointer) = &value else {
        return Err(AggregateReturnRefusal::InvalidValue);
    };
    if pointer.address() != &selected.pointer
        || state.locals.aggregate_object_pointer(CONTRACT_RESULT) != Some(&selected.pointer)
    {
        return Err(AggregateReturnRefusal::InvalidValue);
    }
    if aggregate_copy_reads_uninitialized(state.memory(), &selected.pointer, &selected.layout) {
        return Err(AggregateReturnRefusal::UninitializedRead);
    }
    Ok(value)
}

/// Check the entry-bound destination, even if the body reassigns its parameter.
pub(super) fn complete_parameter(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
) -> Option<RuntimeError> {
    interface.construction_parameter()?;
    let Some(selected) = destination(state, interface) else {
        return Some(RuntimeError::FunctionContract(
            "constructor destination is no longer live".into(),
        ));
    };
    aggregate_copy_reads_uninitialized(state.memory(), &selected.pointer, &selected.layout).then(
        || RuntimeError::FunctionContract("constructor must initialize every value field".into()),
    )
}

pub(super) fn summary_result(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
) -> Option<ProgramValue> {
    let selected = destination(state, interface)?;
    Some(ProgramValue::typed_pointer(
        selected.pointer.clone(),
        interface.return_type(),
    ))
}

/// A certified construction rule, or an explicit external construction-return
/// assumption, justifies these initialized fields. Ordinary owns clauses do not.
/// The call's existing effect transition forgets their old values first.
/// The initialization is a step of the call in progress, which completes it.
pub(super) fn initialize_summary(state: &mut ExecutionState, entry: &ExecutionState) {
    let selected = entry
        .aggregate_destination
        .as_ref()
        .expect("checked destination")
        .clone();
    for field in selected.layout.fields() {
        let pointer = selected.pointer.offset_by_layout(field.offset());
        state.stage_memory(
            state
                .memory()
                .clone()
                .with_initialized_object(&pointer, field.program_type().byte_width()),
        );
    }
}
