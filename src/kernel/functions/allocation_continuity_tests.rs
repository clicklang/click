use super::*;
use crate::kernel::test_terms::*;
use crate::kernel::{CompareRelation, MachineIntegerType, VerificationSession};

#[test]
fn checked_range_bodies_do_not_exempt_other_occurrences_from_heap_inspection() {
    let _session = VerificationSession::enter();
    let base = external_pointer(7_001);
    let cell = ResourceFact::own_composite("cell".into(), vec![int32_pointer(base.clone())]);
    let checked = |fact: &ResourceFact| fact == &cell;
    let inputs = ResourceContext::new().unchecked_with_fact(cell.clone());
    let function = program_function(
        ProgramType::Void,
        "probe",
        vec![],
        program_return(program_void_value()),
    );
    let inspect = |context: &ResourceContext| {
        AllocationCheck::for_resources(context, function.contract_interface(), checked)
    };
    assert_eq!(inspect(&inputs), AllocationCheck::Done);
    let other =
        ResourceFact::own_composite("cell".into(), vec![int32_pointer(external_pointer(7_002))]);
    assert_eq!(
        inspect(&inputs.clone().unchecked_with_fact(other)),
        AllocationCheck::General
    );
    let token = ResourceFact::own_allocation(base, 4);
    assert_eq!(
        inspect(&inputs.clone().unchecked_with_fact(token.clone())),
        AllocationCheck::General
    );
    assert_eq!(
        inspect(&inputs.with_cached_supported_expansion(&cell, vec![token])),
        AllocationCheck::General
    );
}

#[test]
fn an_unchecked_range_body_still_has_to_open_at_the_heap_check() {
    use crate::kernel::program_expression::{int32_literal, variable};

    let _session = VerificationSession::enter();
    let function = program_function(
        ProgramType::Void,
        "reader",
        vec![],
        program_return(program_void_value()),
    )
    .with_composite_resource_definitions(vec![CompositeResourceDefinition::new(
        "cell",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![ResourceSpec::owned_memory(MemorySegment::new(
            variable("p"),
            int32_literal(0),
            int32_literal(1),
        ))],
        vec![],
    )]);
    // The family cannot own an allocation. This occurrence is missing p.
    let folded = ResourceContext::new()
        .unchecked_with_fact(ResourceFact::own_composite("cell".into(), vec![]));
    let interface = function.contract_interface();
    assert_eq!(
        AllocationCheck::for_resources(&folded, interface, |_| false),
        AllocationCheck::OpenRanges
    );
    let state = ExecutionState::new();
    let empty = ResourceContext::new();
    for (input, output, side) in [(&folded, &empty, "input"), (&empty, &folded, "output")] {
        let result = apply_verified_heap_allocation_delta(
            &state,
            input,
            &[],
            &empty,
            false,
            output,
            &BTreeMap::new(),
            interface,
            &PureFactContext::new(),
            &state,
            &state,
            &[],
        );
        assert!(matches!(
            result,
            Err(VerifiedAllocationDeltaError::Runtime(RuntimeError::FunctionContract(reason)))
                if reason == format!("could not inspect {side} allocation effects at call")
        ));
    }
}

#[test]
fn a_move_is_an_interface_promise_not_a_body_proof() {
    let owner = ResourceSpec::composite(ResourceAccessMode::Own, "owner".into(), vec![], vec![]);
    let moved = owner.clone().with_intact_transfer().unwrap();
    assert_ne!(owner, moved);
    assert!(
        owner
            .with_role(ResourceTransferRole::Borrow)
            .with_intact_transfer()
            .is_none()
    );
    let function = program_function(
        ProgramType::Void,
        "f",
        vec![],
        program_return(program_void_value()),
    );
    for (input, output) in [
        (vec![moved.clone()], vec![]),
        (vec![], vec![moved.with_role(ResourceTransferRole::Produce)]),
    ] {
        let function = function.clone().with_resource_summary(input, output);
        let refused =
            crate::kernel::program_function_contract_entry(&ExecutionState::new(), &function, &[]);
        assert!(matches!(refused, Err(message) if message.contains("assumed function interface")));
    }
}

/// [`allocation_continuity`] of two 32-bit sizes.
fn int32_continuity(
    input_base: &Address,
    input_bytes: &KernelTerm,
    output_base: &Address,
    output_bytes: &KernelTerm,
    assumptions: &PureFactContext,
) -> AllocationContinuity {
    allocation_continuity(
        input_base,
        &AllocationSize::int32(input_bytes.clone()),
        output_base,
        &AllocationSize::int32(output_bytes.clone()),
        assumptions,
    )
}

/// Two sizes of different formats are never one allocation's (D5): a pair
/// at one base, or at bases not proven distinct (two external pointers), is
/// refused rather than compared, and distinct blocks stay distinct. Two 64-bit sizes compare
/// at 64 bits.
#[test]
fn continuity_refuses_allocation_sizes_of_different_formats() {
    let base = Address::new(AddressBase::Heap(930_200), AddressOffset::constant(0));
    let other = Address::new(AddressBase::Heap(930_201), AddressOffset::constant(0));
    let count = uint64_var(Variable(930_202));
    let wide = AllocationSize::uint64(stored(machine_binary(
        MachineIntegerType::UInt64,
        crate::kernel::MachineBinaryOp::Multiply,
        count.clone(),
        uint64_literal(4),
    )));
    let narrow = AllocationSize::int32(int32_literal(16));
    let assumptions = PureFactContext::new();
    for (input, output) in [(&wide, &narrow), (&narrow, &wide)] {
        assert_eq!(
            allocation_continuity(&base, input, &base, output, &assumptions),
            AllocationContinuity::CrossKind,
        );
        assert_eq!(
            allocation_continuity(
                &external_pointer(930_203),
                input,
                &external_pointer(930_205),
                output,
                &assumptions,
            ),
            AllocationContinuity::CrossKind,
        );
        assert_eq!(
            allocation_continuity(&base, input, &other, output, &assumptions),
            AllocationContinuity::Distinct,
        );
    }
    assert_eq!(
        allocation_continuity(&base, &wide, &base, &wide, &assumptions),
        AllocationContinuity::Same,
    );
    let other_wide = AllocationSize::uint64(stored(machine_binary(
        MachineIntegerType::UInt64,
        crate::kernel::MachineBinaryOp::Multiply,
        uint64_var(Variable(930_204)),
        uint64_literal(4),
    )));
    let AllocationContinuity::Undecided(field) =
        allocation_continuity(&base, &wide, &base, &other_wide, &assumptions)
    else {
        panic!("symbolic sizes are undecided");
    };
    let (format, relation, operands) = field.producer_view().comparison().unwrap();
    assert!(field.root().is_some());
    assert_eq!(
        (format, relation),
        (MachineIntegerType::UInt64, CompareRelation::Equal)
    );
    let sizes = [wide.byte_operand(), other_wide.byte_operand()];
    for (actual, expected) in operands.into_iter().zip(sizes) {
        let (
            crate::kernel::MachineOperandView::Shared(actual),
            crate::kernel::MachineOperandView::Shared(expected),
        ) = (actual, expected);
        assert_eq!(actual, expected);
    }
    let unequal = assumptions.clone().assume_condition_field(
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::UInt64,
            CompareRelation::Equal,
            sizes,
        ),
        false,
    );
    assert_eq!(
        allocation_continuity(&base, &wide, &base, &other_wide, &unequal),
        AllocationContinuity::Inconsistent,
    );
    let wide_constant = |bytes| AllocationSize::uint64(stored(uint64_literal(bytes)));
    assert_eq!(
        allocation_continuity(
            &base,
            &wide_constant(16),
            &base,
            &wide_constant((1u64 << 32) + 16),
            &assumptions,
        ),
        AllocationContinuity::Inconsistent,
    );
}

#[test]
fn preserved_fold_can_continue_an_allocation_loaded_from_another_block() {
    use crate::kernel::program_expression::{int32_literal, typed_load, variable};

    let slot_type = ProgramType::Int32.ptr().ptr();
    let function = program_function(
        ProgramType::Void,
        "unused",
        vec![],
        program_return(program_void_value()),
    )
    .with_composite_resource_definitions(vec![CompositeResourceDefinition::new(
        "descriptor",
        vec![program_parameter("slot", slot_type)],
        None,
        false,
        vec![
            ResourceSpec::owned_memory(
                MemorySegment::new(variable("slot"), int32_literal(0), int32_literal(1))
                    .with_element_width(ProgramType::Int32.ptr().byte_width()),
            ),
            ResourceSpec::token(
                ResourceAccessMode::Own,
                ResourceFact::ALLOCATION_RESOURCE_NAME.into(),
                vec![
                    typed_load(variable("slot"), ProgramType::Int32.ptr()),
                    int32_literal(4),
                ],
                vec![ProgramType::Int32.ptr(), ProgramType::Int32],
            ),
        ],
        vec![],
    )]);
    let heap = |id| Address::new(AddressBase::Heap(id), AddressOffset::constant(0));
    let consumed = heap(934_000);
    let slot = heap(934_001);
    let bytes = crate::kernel::test_terms::int32_literal(4);
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(consumed.clone(), AllocationSize::int32(bytes.clone()))
        .expect("live input allocation")
        .with_heap_allocation_claim(
            slot.clone(),
            AllocationSize::int32(crate::kernel::test_terms::int32_literal(
                ProgramType::Int32.ptr().byte_width(),
            )),
        )
        .expect("live descriptor")
        .store(slot.clone(), ProgramValue::pointer(consumed.clone()));
    let state = ExecutionState::new().with_memory(memory.clone());
    let input = ResourceContext::new().unchecked_with_fact(ResourceFact::own_allocation(
        consumed.clone(),
        stored(bytes),
    ));
    let kept = ResourceContext::new().unchecked_with_fact(ResourceFact::own_composite(
        "descriptor".into(),
        vec![ProgramValue::typed_pointer(slot, slot_type)],
    ));
    let result = apply_verified_heap_allocation_delta(
        &state,
        &input,
        &[],
        &kept,
        false,
        &ResourceContext::new(),
        &Default::default(),
        function.contract_interface(),
        &PureFactContext::new(),
        &state,
        &state,
        &[],
    )
    .expect("the kept descriptor still supplies the input allocation");
    assert!(result.retired_allocations.is_empty());
    assert!(result.memory.live_heap_block_size(&consumed).is_some());
}

#[test]
fn contract_retirement_invalidates_creation_history_even_with_replacement() {
    let base = Address::new(AddressBase::Heap(930_100), AddressOffset::constant(0));
    let bytes = int32_literal(16);
    let input = ResourceContext::new().unchecked_with_fact(ResourceFact::own_allocation(
        base.clone(),
        stored(bytes.clone()),
    ));
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(base.clone(), AllocationSize::int32(bytes.clone()))
        .expect("live input allocation");
    let mut state = ExecutionState::new()
        .with_population_creation_tracking()
        .with_memory(memory.clone());
    state.record_population_storage_creation(base.base.clone());
    assert!(
        state
            .population_effects
            .creation
            .as_ref()
            .unwrap()
            .created_here(&base.base)
    );
    let replacement_bytes = int32_var(Variable(930_101));
    assert!(matches!(
        int32_continuity(
            &base,
            &bytes,
            &base,
            &replacement_bytes,
            &PureFactContext::new(),
        ),
        AllocationContinuity::Undecided(_)
    ));
    for output in [
        ResourceContext::new(),
        ResourceContext::new().unchecked_with_fact(ResourceFact::own_allocation(
            base.clone(),
            stored(replacement_bytes.clone()),
        )),
    ] {
        let VerifiedAllocationDelta {
            memory: after_memory,
            retired_allocations: retired,
            ..
        } = apply_verified_heap_allocation_delta(
            &state,
            &input,
            &[],
            &ResourceContext::new(),
            false,
            &output,
            &Default::default(),
            &FunctionContractInterface::new(ProgramType::Void, vec![]),
            &PureFactContext::new(),
            &state,
            &state,
            &[],
        )
        .expect("checked allocation retirement");
        assert_eq!(retired.len(), 1);
        assert_eq!(
            retired[0],
            AllocationSize::int32(bytes.clone()).byte_range(base.clone())
        );
        let mut returned = state.clone().with_memory(after_memory);
        for range in retired {
            returned
                .retire_population_storage(&range.base().base)
                .unwrap();
        }
        assert!(
            !returned
                .population_effects
                .creation
                .as_ref()
                .unwrap()
                .created_here(&base.base)
        );
    }
}

fn external_pointer(variable: u64) -> Address {
    Address::new(
        AddressBase::ExternalArgument,
        scale_int32(int32_var(Variable(variable)), 4),
    )
}

#[test]
fn contract_allocation_retirement_respects_initialized_mutex_storage() {
    for continuity_undecided in [false, true] {
        let base = external_pointer(930_004);
        let bytes = int32_literal(48);
        let input = ResourceContext::new()
            .try_compose_with_fact(
                ResourceFact::own_allocation(base.clone(), stored(bytes.clone())),
                &PureFactContext::new(),
            )
            .unwrap();
        let empty = ResourceContext::new();
        let output = if continuity_undecided {
            ResourceContext::new()
                .try_compose_with_fact(
                    ResourceFact::own_allocation(external_pointer(930_005), stored(bytes.clone())),
                    &PureFactContext::new(),
                )
                .unwrap()
        } else {
            ResourceContext::new()
        };
        let interface = FunctionContractInterface::new(ProgramType::Void, vec![]);
        for mutex in [
            base.offset_by_bytes(8),
            Address::symbolic(Variable(930_006)),
        ] {
            let symbolic = matches!(mutex.base, AddressBase::Symbolic(_));
            let state = super::super::mutexes::MutexContext::new(ExecutionState::new())
                .initialize_empty(mutex, 40)
                .unwrap()
                .into_state();
            let result = apply_verified_heap_allocation_delta(
                &state,
                &input,
                &[],
                &empty,
                false,
                &output,
                &Default::default(),
                &interface,
                &PureFactContext::new(),
                &state,
                &state,
                &[],
            );
            if symbolic {
                assert!(matches!(
                    result,
                    Err(VerifiedAllocationDeltaError::Runtime(
                        RuntimeError::MutexStorageSeparationRequired { .. }
                    ))
                ));
            } else {
                assert!(matches!(
                    result,
                    Err(VerifiedAllocationDeltaError::Runtime(
                        RuntimeError::MutexStorageInUse { .. }
                    ))
                ));
            }
        }
    }
}

#[test]
fn continuity_requires_both_the_allocation_base_and_size() {
    let assumptions = PureFactContext::new();
    let input = external_pointer(930_000);
    assert_eq!(
        int32_continuity(
            &input,
            &int32_literal(4),
            &input,
            &int32_literal(4),
            &assumptions,
        ),
        AllocationContinuity::Same,
    );
    assert_eq!(
        int32_continuity(
            &input,
            &int32_literal(4),
            &input,
            &int32_literal(8),
            &assumptions,
        ),
        AllocationContinuity::Inconsistent,
    );
    assert_eq!(
        int32_continuity(
            &Address::new(AddressBase::Heap(930_002), AddressOffset::constant(0)),
            &int32_literal(4),
            &Address::new(AddressBase::Heap(930_003), AddressOffset::constant(0)),
            &int32_literal(4),
            &assumptions,
        ),
        AllocationContinuity::Distinct,
    );

    let other = external_pointer(930_001);
    assert_eq!(
        int32_continuity(
            &input,
            &int32_literal(4),
            &other,
            &int32_literal(4),
            &assumptions,
        ),
        AllocationContinuity::Undecided(StoredConditionTerm::address_equal(&input, &other)),
    );
}

#[test]
fn allocation_size_continuity_uses_graph_with_state_scope() {
    let _session = crate::kernel::VerificationSession::enter();
    let before = crate::kernel::intern_memory(SymbolicMemory::new().with_block("alloc-size", 8));
    let pointer = |index| Address::new("alloc-size".into(), scale_int32(index, 4));
    let load = |memory: &SharedMemory, index| {
        int32_var(crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &pointer(index),
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let (a, b) = (int32_var(Variable(930_010)), int32_var(Variable(930_011)));
    let after = crate::kernel::intern_memory(before.memory().clone().store(
        pointer(b.clone()),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let size = |value| int32_sum(value, int32_literal(1));
    let input_size = size(load(&before, a.clone()));
    let output_size = size(load(&before, b.clone()));
    let later_size = size(load(&after, b.clone()));
    let base = external_pointer(930_012);
    let premise = root_condition::int32_equal(a, b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    let _scope = branch.enter_id_scope();

    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert_eq!(
        int32_continuity(&base, &input_size, &base, &output_size, &branch),
        AllocationContinuity::Same,
    );
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
    for (size, context) in [(&later_size, &branch), (&output_size, &parent)] {
        assert!(matches!(
            int32_continuity(&base, &input_size, &base, size, context),
            AllocationContinuity::Undecided(field) if matches!(field.producer_view().comparison(), Some((MachineIntegerType::Int32, CompareRelation::Equal, _))),
        ));
    }
    assert_ne!(
        int32_continuity(
            &base,
            &input_size,
            &external_pointer(930_013),
            &output_size,
            &branch
        ),
        AllocationContinuity::Same,
    );
}

/// One allocation is lent to a helper beside storage the caller keeps.
fn allocation_companion_call(unrelated: u64) -> (Address, ExecutionState, ExecutionState) {
    let base = Address::new(AddressBase::Heap(984_000), AddressOffset::constant(0));
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(base.clone(), AllocationSize::int32(4))
        .unwrap();
    let mut caller = ExecutionState::new()
        .with_memory(memory)
        .with_population_creation_tracking();
    caller.record_population_storage_creation(base.base.clone());
    for id in 0..unrelated {
        caller.record_population_storage_creation(AddressBase::Heap(985_000 + id));
    }
    let mut callee = caller.clone();
    Arc::make_mut(&mut callee.population_effects).creation = Some(
        caller
            .population_effects
            .creation
            .as_ref()
            .unwrap()
            .enter_call(),
    );
    let input = ResourceFact::own_allocation(base.clone(), 4);
    let lent = transfer_population_call_facts(
        callee.clone(),
        &caller,
        &callee,
        &caller,
        std::iter::once(&input),
        &[],
        &PureFactContext::new(),
    )
    .unwrap();
    (base, caller, lent)
}

#[test]
fn allocation_companion_returns_through_a_proven_alias_only() {
    let _session = VerificationSession::enter();
    let (base, caller, callee) = allocation_companion_call(0);
    let alias = Address::symbolic(Variable(984_001));
    let output = ResourceFact::own_allocation(alias.clone(), 4);
    let missing = PureFactContext::new();
    let proven = missing.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&alias, &base.clone()),
        true,
    );
    let caller_events = caller.population_effects.creation.as_ref().unwrap();
    for (facts, accepted) in [(&missing, false), (&proven, true)] {
        let returned = transfer_population_call_facts(
            callee.clone(),
            &callee,
            &caller,
            &callee,
            std::iter::once(&output),
            &[],
            facts,
        )
        .unwrap();
        let finished = returned
            .population_effects
            .creation
            .as_ref()
            .unwrap()
            .finish_call(caller_events);
        if accepted {
            let resumed = finished.unwrap();
            assert!(resumed.created_here(&base.base));
            assert!(resumed.retired(&base.base).is_ok());
        } else {
            assert!(matches!(finished,
                Err(crate::kernel::population_authority::storage_creation::CreationRefusal::OutstandingOwnership)));
        }
    }
}

#[test]
fn a_return_alias_does_not_recreate_a_retired_cleanup_anchor() {
    let _session = VerificationSession::enter();
    let (base, caller, mut callee) = allocation_companion_call(0);
    callee.retire_population_storage(&base.base).unwrap();
    let alias = Address::symbolic(Variable(984_002));
    let output = ResourceFact::own_allocation(alias.clone(), 4);
    let facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&alias, &base.clone()),
        true,
    );
    let returned = transfer_population_call_facts(
        callee.clone(),
        &callee,
        &caller,
        &callee,
        std::iter::once(&output),
        &[],
        &facts,
    )
    .unwrap();
    let finished = returned
        .population_effects
        .creation
        .as_ref()
        .unwrap()
        .finish_call(caller.population_effects.creation.as_ref().unwrap())
        .unwrap();
    assert!(!finished.tracks_storage_anchor(&base.base));
    assert!(!finished.created_here(&base.base));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/functions/allocation_continuity_tests.rs");
}

/// A contract's `uint64` `allocation` byte count is a 64-bit size only
/// under `malloc`'s decision (`design/heap-allocation-sizes.md`, stage 3): a product
/// `n * 4u64` needs `1 <= n <= PTRDIFF_MAX / 4` decided, a product of two
/// symbolic factors is never one, and a constant that fits a 32-bit size is
/// that size. A clause already established elsewhere (a contract's own
/// entry clause, a held body) is assumed.
#[test]
fn a_contract_uint64_allocation_size_needs_the_no_wrap_decision() {
    let count = int32_var(Variable(930_300));
    let other = int32_var(Variable(930_301));
    let product = machine_arithmetic(
        MachineIntegerType::UInt64,
        crate::kernel::MachineBinaryOp::Multiply,
        count.clone(),
        uint64_literal(4),
    );
    let unbounded = PureFactContext::new();
    let bounded = [
        root_condition::uint64_greater_than(count.clone(), uint64_literal(0)),
        root_condition::uint64_less_equal(count.clone(), uint64_literal(1000)),
        root_condition::uint64_greater_than(other.clone(), uint64_literal(0)),
        root_condition::uint64_less_equal(other.clone(), uint64_literal(1000)),
    ]
    .into_iter()
    .fold(PureFactContext::new(), |context, condition| {
        context.assume_condition_field(condition, true)
    });

    let product = uint64_value(product);
    assert_eq!(
        uint64_allocation_size_argument(&ProgramValue::uint64_literal(16), &unbounded),
        Ok(crate::kernel::test_terms::int32_literal_value(16)),
    );
    assert!(matches!(
        uint64_allocation_size_argument(&product, &unbounded),
        Err(RuntimeError::FunctionContract(_)),
    ));
    assert_eq!(
        uint64_allocation_size_argument(&product, &bounded),
        Ok(product.clone()),
    );
    assert_eq!(
        uint64_allocation_size_argument(&product, &unbounded.clone().assume_entry_clause_spans()),
        Ok(product.clone()),
    );
    let symbolic_product = uint64_value(machine_arithmetic(
        MachineIntegerType::UInt64,
        MachineBinaryOp::Multiply,
        count.clone(),
        other,
    ));
    assert!(matches!(
        uint64_allocation_size_argument(&symbolic_product, &bounded),
        Err(RuntimeError::FunctionContract(_)),
    ));
    assert!(matches!(
        uint64_allocation_size_argument(&ProgramValue::uint64_literal(0), &unbounded),
        Err(RuntimeError::FunctionContract(_)),
    ));
    assert!(matches!(
        uint64_allocation_size_argument(&ProgramValue::uint64_literal(u64::MAX), &unbounded),
        Err(RuntimeError::FunctionContract(_)),
    ));
}
