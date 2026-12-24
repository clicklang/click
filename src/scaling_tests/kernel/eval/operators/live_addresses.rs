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
                let mut resources = ResourceContext::new();
                if held {
                    resources = resources.unchecked_with_fact(range(pointer.clone(), 0));
                }
                let mut facts = PureFactContext::new();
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
                resources.synchronize_memory_equalities(&facts);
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
