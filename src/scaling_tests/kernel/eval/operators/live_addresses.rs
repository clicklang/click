/// `facts` as a proof holds them by the time it reaches a comparison: an earlier
/// question built the context's indexes, and a fact has been added since.
fn already_asked(facts: PureFactContext) -> PureFactContext {
    let [left, right] = [999_100, 999_101]
        .map(|id| Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32.ptr()));
    pointer_comparison_requirement(&ExecutionState::new(), &left, &right)
        .expect("two pointers of unrelated origin")
        .comparison_is_stated(&facts);
    facts.assume_condition_field(
        StoredConditionTerm::address_equal(left.address(), &Address::null()),
        false,
    )
}

/// Comparing two addresses asks whether each object is live. The answer comes
/// from the operand's own block and the one supplier its equality class
/// selects, whatever else the function holds or knows. The requirement of a
/// pointer comparison asks the same.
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
                let second = Address::symbolic(Variable(994_001));
                let mut resources = ResourceContext::new_with_equalities(&facts)
                    .unchecked_with_fact(range(second.clone(), 0));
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
                let facts = already_asked(facts);
                resources.admit_memory_input(&facts);
                let state = ExecutionState::new().with_resource_context(resources);
                let (live, work) = crate::instrumentation::measure_deterministic_work(|| {
                    object_is_live(&state, &pointer, &facts)
                });
                assert_eq!(live, held, "{grow}, size={size}");
                // What is held also settles a comparison with another held block.
                let typed =
                    |address: &Address| Pointer::new(address.clone(), ProgramType::Int32.ptr());
                let owed =
                    pointer_comparison_requirement(&state, &typed(&pointer), &typed(&second))
                        .expect("two pointers of unrelated origin");
                let (stated, comparing) =
                    crate::instrumentation::measure_deterministic_work(|| {
                        owed.comparison_is_stated(&facts)
                    });
                assert_eq!(stated, held, "{grow}, size={size}");
                work + comparing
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

/// An integer's own terms are looked at up to a fixed number. A conversion past
/// it is refused, not passed over.
#[test]
fn addresses_are_looked_for_in_bounded_work() {
    let _session = crate::kernel::VerificationSession::enter();
    let samples = [8u64, 32, 128, 1024].map(|size| {
        let word = |id| crate::kernel::test_terms::uint64_var(Variable(998_000 + id));
        let sum = |first| {
            let root = (1..size).fold(first, |sum, id| {
                KernelTerm::machine_binary_shared(
                    MachineIntegerType::UInt64,
                    crate::kernel::MachineBinaryOp::Add,
                    [sum, word(id)],
                )
            });
            ProgramValue::UInt64(
                crate::kernel::primitives::RetainedUInt64::from_exact_root(&root)
                    .expect("a uint64 term"),
            )
        };
        let plain = sum(word(0));
        let made = sum(KernelTerm::integer_pointer_word(&Address::symbolic(
            Variable(997_000),
        )));
        let other = sum(word(5_000));
        let (converted, visible) =
            crate::instrumentation::measure_deterministic_work(|| converted_pointers(&plain));
        assert!(converted.is_some_and(|converted| converted.pointers.is_empty()));
        let (owed, work) = crate::instrumentation::measure_deterministic_work(|| {
            integers_used_together_requirement(
                &ExecutionState::new(),
                IntegerUse::Comparison,
                [&made, &other],
            )
        });
        let owed = owed.expect("one side was made from a pointer");
        let refused = Proposition::condition_is(StoredConditionTerm::constant(false), true);
        assert_eq!(*owed.proposition() == refused, size == 1024, "size={size}");
        let owed = integers_used_together_requirement(
            &ExecutionState::new(),
            IntegerUse::Arithmetic,
            [&made, &other],
        );
        assert!(owed.is_none(), "size={size}");
        work.max(visible)
    });
    assert!(
        samples[3] <= samples[2] + 4 * INTEGER_TERMS_CHECKED,
        "{samples:?}"
    );
}

/// What a comparison owes is read from the two operands alone. It is stated
/// the same way, for the same work, whatever blocks, resources and facts the
/// function has, and a fact that states it is found by its own key.
#[test]
fn a_comparisons_requirement_ignores_the_rest_of_the_state() {
    for of_integers in [false, true] {
        for grow in ["freed", "live", "resources", "facts", "aliases"] {
            let samples = [8u64, 32, 128].map(|size| {
                let _session = crate::kernel::VerificationSession::enter();
                let word = || AllocationSize::int32(4);
                let old = Address::symbolic(Variable(997_000));
                let new = Address::new(AddressBase::Heap(996_000), AddressOffset::constant(0));
                let mut facts = PureFactContext::new();
                let mut resources = ResourceContext::new_with_equalities(&facts);
                let mut memory = crate::kernel::SymbolicMemory::new()
                    .with_heap_allocation_claim(new.clone(), word())
                    .expect("a new allocation");
                for index in 1..=size {
                    let other = Address::symbolic(Variable(997_000 + index));
                    let equal_to =
                        |address: &Address| StoredConditionTerm::address_equal(address, &other);
                    match grow {
                        "resources" => {
                            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                                MemoryRange::new_with_element_width(
                                    other,
                                    &int32_literal(0),
                                    &int32_literal(1),
                                    4,
                                ),
                            ));
                        }
                        "facts" => {
                            facts = facts.assume_condition_field(equal_to(&Address::null()), false);
                        }
                        "aliases" => facts = facts.assume_condition_field(equal_to(&old), true),
                        _ => {
                            let block = Address::new(
                                AddressBase::Heap(996_000 + index),
                                AddressOffset::constant(0),
                            );
                            memory = memory
                                .with_heap_allocation_claim(block.clone(), word())
                                .expect("a new allocation");
                            if grow == "freed" {
                                memory = memory
                                    .free_heap_block(&block, &facts)
                                    .expect("a live block");
                            }
                        }
                    }
                }
                let facts = already_asked(facts);
                resources.admit_memory_input(&facts);
                let state = ExecutionState::new()
                    .with_memory(memory)
                    .with_resource_context(resources);
                let requirement = || {
                    if of_integers {
                        let [old, new] = [&old, &new].map(|address| {
                            crate::kernel::test_terms::uint64_value(
                                crate::kernel::test_terms::integer_address(address),
                            )
                        });
                        integers_used_together_requirement(
                            &state,
                            IntegerUse::Comparison,
                            [&old, &new],
                        )
                    } else {
                        let pointer = |address: &Address| {
                            Pointer::new(address.clone(), ProgramType::Int32.ptr())
                        };
                        pointer_comparison_requirement(&state, &pointer(&old), &pointer(&new))
                    }
                    .expect("two pointers of unrelated origin")
                };
                let (owed, stating) =
                    crate::instrumentation::measure_deterministic_work(requirement);
                let (stated, missing) = crate::instrumentation::measure_deterministic_work(|| {
                    owed.comparison_is_stated(&facts)
                });
                assert!(!stated, "{grow}, size={size}");
                let known = facts.clone().assume_proposition(owed.proposition().clone());
                let (stated, finding) = crate::instrumentation::measure_deterministic_work(|| {
                    owed.comparison_is_stated(&known)
                });
                assert!(stated, "{grow}, size={size}");
                // `k > 0 && p == q`, with the fact stated under `k > 0`.
                let under = |goal: Proposition| {
                    let guard = StoredConditionTerm::variable(Variable(994_000));
                    Proposition::Implies(
                        Box::new(Proposition::condition_is(guard, true)),
                        Box::new(goal),
                    )
                };
                let Proposition::Or(side, _) = owed.proposition() else {
                    panic!("a requirement is a disjunction")
                };
                let known = facts.assume_proposition(under((**side).clone()));
                let guarded = owed.clone().map_proposition(under);
                let (stated, under_guard) =
                    crate::instrumentation::measure_deterministic_work(|| {
                        guarded.comparison_is_stated(&known)
                    });
                assert!(stated, "{grow}, size={size}");
                assert!(!owed.comparison_is_stated(&known), "{grow}, size={size}");
                stating + missing + finding + under_guard
            });
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 64),
                "{grow}, of integers: {of_integers}: {samples:?}"
            );
        }
    }
}

/// Two pointers stated to be steps from one base may be compared, whatever the
/// base points to. That is a lookup of their origins' classes, however many
/// other pointers were stepped from it. Equal addresses alone do not count.
#[test]
fn pointers_stepped_from_one_base_are_found_by_class() {
    let pointer = |id: u64| Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32.ptr());
    for stated in [true, false] {
        let samples = [8u64, 32, 128].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let base = pointer(995_000);
            let mut facts = PureFactContext::new();
            for index in 1..=size {
                let step = Pointer::new(
                    Address::new(
                        base.address().base.clone(),
                        AddressOffset::constant(4 * index as i64),
                    ),
                    ProgramType::Int32.ptr(),
                );
                let other = pointer(995_000 + index);
                facts = facts.assume_proposition(if stated {
                    Proposition::Equal(
                        Term::ProgramValue(ProgramValue::Pointer(other).into()),
                        Term::ProgramValue(ProgramValue::Pointer(step).into()),
                    )
                } else {
                    Proposition::condition_is(
                        StoredConditionTerm::address_equal(other.address(), step.address()),
                        true,
                    )
                });
            }
            let facts = already_asked(facts);
            let owed = pointer_comparison_requirement(
                &ExecutionState::new(),
                &pointer(995_001),
                &pointer(995_000 + size),
            )
            .expect("two pointers whose terms show no common origin");
            let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                owed.comparison_is_stated(&facts)
            });
            // The addresses are known to differ, so only equal provenance or
            // that can show it; both are decided without a scan.
            assert!(found || !stated, "size={size}");
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "stated: {stated}: {samples:?}"
        );
    }
}

/// The rule reads the origins, not the addresses: pointers known only to have
/// equal addresses are not shown to be one pointer or apart.
#[test]
fn equal_addresses_alone_do_not_allow_a_comparison() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = |id: u64| Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32.ptr());
    let (left, right) = (pointer(994_000), pointer(994_001));
    let owed = pointer_comparison_requirement(&ExecutionState::new(), &left, &right)
        .expect("two pointers of unrelated origin");
    let addresses = PureFactContext::new().assume_proposition(Proposition::condition_is(
        StoredConditionTerm::address_equal(left.address(), right.address()),
        true,
    ));
    assert!(!owed.comparison_is_stated(&addresses));
    let pointers = PureFactContext::new().assume_proposition(Proposition::Equal(
        Term::ProgramValue(ProgramValue::Pointer(left).into()),
        Term::ProgramValue(ProgramValue::Pointer(right).into()),
    ));
    assert!(owed.comparison_is_stated(&pointers));
}
