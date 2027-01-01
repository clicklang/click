/// Comparing two addresses asks whether each object is live. The answer comes
/// from the operand's own block and the one supplier its equality class
/// selects, whatever else the function holds or knows.
#[test]
fn live_object_checks_ignore_unrelated_resources_facts_and_aliases() {
    for grow in ["resources", "facts", "aliases", "siblings"] {
        for held in [true, false] {
            let samples = [8u64, 32, 128].map(|size| {
                let _session = crate::kernel::VerificationSession::enter();
                let pointer = Address::symbolic(Variable(994_000));
                let range = |base: Address, start: u32| {
                    ResourceFact::own_memory(MemoryRange::new_with_element_width(
                        base,
                        &int32_literal(start),
                        &int32_literal(start + 1),
                        4,
                    ))
                };
                let mut facts = PureFactContext::new();
                let mut resources = ResourceContext::new_with_equalities(&facts);
                if held {
                    resources = resources.unchecked_with_fact(range(pointer.clone(), 0));
                }
                for index in 0..size {
                    let other = Address::symbolic(Variable(994_100 + index));
                    match grow {
                        "resources" => {
                            resources = resources.unchecked_with_fact(range(other, 0));
                        }
                        "siblings" => {
                            resources = resources
                                .unchecked_with_fact(range(pointer.clone(), 2 * index as u32 + 2));
                        }
                        _ => {
                            let to = if grow == "aliases" {
                                pointer.clone()
                            } else {
                                Address::symbolic(Variable(994_600 + index))
                            };
                            facts = facts.assume_condition_field(
                                StoredConditionTerm::address_equal(&to, &other),
                                true,
                            );
                        }
                    }
                }
                resources.admit_memory_input(&facts);
                let state = ExecutionState::new().with_resource_context(resources);
                let (live, work) = crate::instrumentation::measure_deterministic_work(|| {
                    object_is_live(&state, &pointer, &facts)
                });
                assert_eq!(live, held, "{grow}, size={size}");
                work
            });
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 64),
                "{grow}, held={held}: {samples:?}"
            );
        }
    }
}

/// A block a call returned may have an allocation and no cells. Whether it is
/// live is one lookup of its own allocation, however many others are recorded.
#[test]
fn live_allocation_checks_ignore_unrelated_allocations() {
    for held in [true, false] {
        let samples = [8u64, 32, 128].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let block = |index: u64| {
                Address::new(
                    AddressBase::Heap(995_000 + index),
                    AddressOffset::constant(0),
                )
            };
            let mut memory = crate::kernel::SymbolicMemory::new();
            for index in u64::from(!held)..=size {
                memory = memory
                    .with_heap_allocation_claim(block(index), AllocationSize::int32(4))
                    .expect("a new allocation");
            }
            let state = ExecutionState::new().with_memory(memory);
            let facts = PureFactContext::new();
            let (live, work) = crate::instrumentation::measure_deterministic_work(|| {
                object_is_live(&state, &block(0), &facts)
            });
            assert_eq!(live, held, "size={size}");
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "held={held}: {samples:?}"
        );
    }
}

/// Whether a comparison may meet a stale pointer is a question about its two
/// operands, however many blocks were freed, are live or were returned by
/// calls, whatever is held, and however many pointers equal the operand.
#[test]
fn possibly_stale_comparisons_ignore_unrelated_blocks_and_resources() {
    for grow in ["freed", "live", "returned", "resources", "aliases"] {
        for returned in [true, false] {
            for shown in [true, false] {
                let samples = [8u64, 32, 128].map(|size| {
                    let _session = crate::kernel::VerificationSession::enter();
                    let heap = |id: u64| {
                        Address::new(AddressBase::Heap(996_000 + id), AddressOffset::constant(0))
                    };
                    let own = |base: Address| {
                        ResourceFact::own_memory(MemoryRange::new_with_element_width(
                            base,
                            &int32_literal(0),
                            &int32_literal(1),
                            4,
                        ))
                    };
                    let word = || AllocationSize::int32(4);
                    let old = Address::symbolic(Variable(997_000));
                    let mut facts = PureFactContext::new();
                    let new = if returned {
                        Address::symbolic(Variable(998_000))
                    } else {
                        heap(0)
                    };
                    let mut resources = ResourceContext::new_with_equalities(&facts);
                    // The comparison is defined only when both pointers are shown live.
                    resources = resources.unchecked_with_fact(own(new.clone()));
                    let mut memory = crate::kernel::SymbolicMemory::new();
                    if shown {
                        resources = resources.unchecked_with_fact(own(old.clone()));
                    }
                    for index in 1..=size {
                        let other = Address::symbolic(Variable(997_000 + index));
                        match grow {
                            "resources" => {
                                resources = resources.unchecked_with_fact(own(other));
                            }
                            "aliases" => {
                                facts = facts.assume_condition_field(
                                    StoredConditionTerm::address_equal(&old, &other),
                                    true,
                                );
                            }
                            "returned" => {
                                memory = memory
                                    .with_heap_allocation_claim(other, word())
                                    .expect("a new allocation");
                            }
                            _ => {
                                memory = memory
                                    .with_heap_allocation_claim(heap(index), word())
                                    .expect("a new allocation");
                                if grow == "freed" {
                                    memory = memory
                                        .free_heap_block(&heap(index), &facts)
                                        .expect("a live block");
                                }
                            }
                        }
                    }
                    let memory = memory
                        .with_heap_allocation_claim(new.clone(), word())
                        .expect("a new allocation");
                    resources.admit_memory_input(&facts);
                    let state = ExecutionState::new()
                        .with_memory(memory)
                        .with_resource_context(resources);
                    let (stale, work) = crate::instrumentation::measure_deterministic_work(|| {
                        compares_with_possibly_stale_pointer(&state, &old, &new, &facts)
                    });
                    assert_eq!(stale, !shown, "{grow}, size={size}");
                    work
                });
                assert!(
                    samples.iter().all(|work| *work <= samples[0] + 64),
                    "{grow}, returned={returned}, shown={shown}: {samples:?}"
                );
            }
        }
    }
}

/// Only a fixed number of the resources that name a pointer are asked whether
/// they show it live, whether the function owns or views them.
#[test]
fn a_fixed_number_of_resources_about_a_pointer_are_asked() {
    for owned in [true, false] {
        let samples = [8u64, 32, 128, 512].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let pointer = Address::symbolic(Variable(999_600));
            let facts = PureFactContext::new();
            let mut resources = ResourceContext::new_with_equalities(&facts);
            for index in 0..size {
                let arguments = vec![ProgramValue::Pointer(crate::kernel::Pointer::new(
                    pointer.clone(),
                    ProgramType::Int32.ptr(),
                ))];
                let name = format!("note{index}");
                resources = resources.unchecked_with_fact(if owned {
                    ResourceFact::own_composite(name, arguments)
                } else {
                    ResourceFact::view_composite(name, arguments)
                });
            }
            let mut state = ExecutionState::new().with_resource_context(resources);
            state.resource_definitions = Some(Vec::new().into());
            let (shown, work) = crate::instrumentation::measure_deterministic_work(|| {
                is_shown_by_held_resource(&state, &pointer, &facts)
            });
            assert!(!shown, "owned={owned}, size={size}");
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 8),
            "owned={owned}: {samples:?}"
        );
    }
}

/// Whether an operation combines the integers of possibly stale pointers is
/// a question about its operands and one entry of each heap record, however many
/// blocks were freed, are live or were returned, and whatever is held.
#[test]
fn possibly_stale_integers_ignore_unrelated_blocks_and_resources() {
    for grow in [
        "freed",
        "live",
        "returned",
        "claimed",
        "resources",
        "aliases",
    ] {
        for shown in [true, false] {
            let samples = [8u64, 32, 128].map(|size| {
                let _session = crate::kernel::VerificationSession::enter();
                let heap = |id: u64| {
                    Address::new(AddressBase::Heap(996_000 + id), AddressOffset::constant(0))
                };
                let own = |base: Address| {
                    ResourceFact::own_memory(MemoryRange::new_with_element_width(
                        base,
                        &int32_literal(0),
                        &int32_literal(1),
                        4,
                    ))
                };
                let word = || AllocationSize::int32(4);
                let old = Address::symbolic(Variable(997_000));
                let mut facts = PureFactContext::new();
                let mut resources = ResourceContext::new_with_equalities(&facts);
                let mut memory = crate::kernel::SymbolicMemory::new();
                if shown {
                    resources = resources.unchecked_with_fact(own(old.clone()));
                }
                for index in 1..=size {
                    let other = Address::symbolic(Variable(997_000 + index));
                    match grow {
                        "resources" => resources = resources.unchecked_with_fact(own(other)),
                        "aliases" => {
                            facts = facts.assume_condition_field(
                                StoredConditionTerm::address_equal(&old, &other),
                                true,
                            );
                        }
                        "returned" => {
                            memory = memory
                                .with_heap_allocation_claim(other, word())
                                .expect("a new allocation");
                        }
                        "claimed" => {
                            memory = memory
                                .with_heap_allocation_claim(other, word())
                                .expect("an entry allocation");
                        }
                        _ => {
                            memory = memory
                                .with_heap_allocation_claim(heap(index), word())
                                .expect("a new allocation");
                            if grow == "freed" {
                                memory = memory
                                    .free_heap_block(&heap(index), &facts)
                                    .expect("a live block");
                            }
                        }
                    }
                }
                let memory = memory
                    .with_heap_allocation_claim(heap(0), word())
                    .expect("a new allocation");
                resources.admit_memory_input(&facts);
                let state = ExecutionState::new()
                    .with_memory(memory)
                    .with_resource_context(resources);
                let integers = [&old, &heap(0)].map(|address| {
                    crate::kernel::test_terms::uint64_value(
                        crate::kernel::test_terms::integer_address(address),
                    )
                });
                let (stale, work) = crate::instrumentation::measure_deterministic_work(|| {
                    combines_possibly_stale_integers(&state, [&integers[0], &integers[1]], &facts)
                });
                assert_eq!(stale, !shown, "{grow}, size={size}");
                work
            });
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 64),
                "{grow}, shown={shown}: {samples:?}"
            );
        }
    }
}

/// An integer's own terms are looked at up to a fixed number.
#[test]
fn addresses_are_looked_for_in_bounded_work() {
    let _session = crate::kernel::VerificationSession::enter();
    let facts = PureFactContext::new();
    let samples = [8u64, 32, 128, 1024].map(|size| {
        let word = |id| crate::kernel::test_terms::uint64_var(Variable(998_000 + id));
        let sum = |first| {
            (1..size).fold(first, |sum, id| {
                KernelTerm::machine_binary_shared(
                    MachineIntegerType::UInt64,
                    crate::kernel::MachineBinaryOp::Add,
                    [sum, word(id)],
                )
            })
        };
        let plain = sum(word(0));
        let mut found = Vec::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            addresses_in(Some(plain), &facts, &mut found)
        });
        assert!(found.is_empty());
        assert_eq!(work, 0, "a sum of variables is not looked at");
        // An address under the sum is found as far as the terms are looked at.
        let pointer = Address::symbolic(Variable(997_000));
        let sum = sum(crate::kernel::test_terms::integer_address(&pointer));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            addresses_in(Some(sum), &facts, &mut found)
        });
        assert_eq!(found.len(), usize::from(size <= 128));
        work
    });
    assert!(
        samples[3] <= samples[2] + 4 * INTEGER_TERMS_CHECKED,
        "{samples:?}"
    );
}
