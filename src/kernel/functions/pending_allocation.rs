use super::*;

/// Recognize the success transfer that the heap's pending-allocation rule
/// implements. The two produced resources must describe the same entire new
/// block. Check their evaluated coordinates so casts and element widths in
/// either clause need no special treatment here.
pub(super) fn prepare(
    interface: &FunctionContractInterface,
    entry: &ExecutionState,
    effect: &ExecutionState,
    identity: Variable,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<AllocationSize>> {
    if !interface.fresh_result_allocation()
        || !interface.return_type().is_object_pointer()
        || !interface.resource_requires().is_empty()
        || !interface.contract_ensures().is_empty()
        || !interface.exceptional_signature().is_empty()
        || effect.memory().heap_identity_in_use(identity.0)
    {
        return Ok(None);
    }
    let [first, second] = interface.resource_ensures() else {
        return Ok(None);
    };
    if ![first, second].into_iter().all(|resource| {
        resource.role() == ResourceTransferRole::Produce
            && resource.access() == ResourceAccessMode::Own
            && resource.quantity() == &ResourceQuantity::One
            && resource
                .guard()
                .is_some_and(crate::kernel::object_types::result_nonnull)
    }) {
        return Ok(None);
    }
    let (allocation, storage) = match (first.term(), second.term()) {
        (ResourceTerm::Token { .. }, ResourceTerm::Memory(segment))
            if segment.is_uninitialized() =>
        {
            (first, second)
        }
        (ResourceTerm::Memory(segment), ResourceTerm::Token { .. })
            if segment.is_uninitialized() =>
        {
            (second, first)
        }
        _ => return Ok(None),
    };

    let base = Address::new(AddressBase::Heap(identity.0), AddressOffset::constant(0));
    let mut success = effect.clone();
    stage_contract_result(
        &mut success,
        interface,
        ProgramValue::typed_pointer(base.clone(), interface.return_type()),
    );
    let Ok(allocation) = evaluate_function_resource_spec_with_entry(
        entry,
        &success,
        allocation,
        assumptions,
        budget,
    )?
    else {
        return Ok(None);
    };
    let Some((pointer, bytes)) = allocation.allocation_size() else {
        return Ok(None);
    };
    let one = crate::kernel::KernelTerm::int32_literal(1);
    let positive = match bytes.kind() {
        AllocationSizeKind::Int32 => StoredConditionTerm::machine_compare_views(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [MachineOperandView::Shared(&one), bytes.byte_operand()],
        ),
        AllocationSizeKind::UInt64 => bytes.contains_at_least(1),
    };
    if pointer.address() != &base
        || assumptions.decide_boolean_operand(positive.producer_view()) != Some(true)
    {
        return Ok(None);
    }
    let Ok(storage) =
        evaluate_function_resource_spec_with_entry(entry, &success, storage, assumptions, budget)?
    else {
        return Ok(None);
    };
    let Some(range) = storage.memory_own_range() else {
        return Ok(None);
    };
    let width = range.element_width();
    let Some(count) = bytes.stored_element_count(width) else {
        return Ok(None);
    };
    // The token canonicalizes small constant size_t sizes to int32. Keep
    // the clause's wide index format when checking that same constant range.
    let entire_block = if range.kind() == RangeIndexKind::UInt64
        && bytes.kind() == AllocationSizeKind::Int32
        && let Some(count) = count.as_const()
    {
        MemoryRange::new_wide(
            base,
            crate::kernel::MachineOperandView::Shared(&crate::kernel::KernelTerm::machine_word(
                crate::kernel::MachineIntegerType::UInt64,
                0,
            )),
            crate::kernel::MachineOperandView::Shared(&crate::kernel::KernelTerm::machine_word(
                crate::kernel::MachineIntegerType::UInt64,
                u128::from(count),
            )),
            width,
        )
    } else {
        bytes.range_with_stored_count(base, count, width)
    };
    Ok(crate::kernel::resources_directly_match(
        storage.resource(),
        &Resource::Memory(entire_block),
        assumptions,
    )
    .then_some(bytes))
}
