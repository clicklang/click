/// A pointer the facts equate with one into a local is placed there by one
/// lookup, for its use and for a step from it, however many pointers equal it,
/// locals ended or are live, or other equalities are known.
#[test]
fn a_pointer_known_equal_to_a_local_is_placed_without_visiting_others() {
    let local = |index: u64| SymbolicMemory::local_pointer(format!("place_{index}").as_str());
    for grow in ["aliases", "ended", "live", "facts"] {
        for ended in [true, false] {
            let samples = [8u64, 32, 128].map(|size| {
                let _session = crate::kernel::VerificationSession::enter();
                let equal = |facts: PureFactContext, left: &Address, right: &Address| {
                    facts.assume_condition_field(
                        StoredConditionTerm::address_equal(left, right),
                        true,
                    )
                };
                let returned = Address::symbolic(Variable(998_000));
                let mut facts = equal(PureFactContext::new(), &returned, &local(0));
                let mut memory = SymbolicMemory::new().with_block(local(0).base.clone(), 8u32);
                for index in 1..=size {
                    let other = Address::symbolic(Variable(998_000 + index));
                    match grow {
                        "aliases" => facts = equal(facts, &other, &returned),
                        "facts" => {
                            let to = Address::symbolic(Variable(998_500 + index));
                            facts = equal(facts, &other, &to);
                        }
                        _ => {
                            memory = memory.with_block(local(index).base.clone(), 8u32);
                            if grow == "ended" {
                                memory = memory.without_local_block(&local(index).base);
                            }
                        }
                    }
                }
                if ended {
                    memory = memory.without_local_block(&local(0).base);
                }
                let state = ExecutionState::new().with_memory(memory);
                let pointer =
                    ProgramValue::typed_pointer(returned.clone(), ProgramType::Int32.ptr());
                let (stale, use_work) = crate::instrumentation::measure_deterministic_work(|| {
                    super::super::expression::freed_pointer_use(&state, &pointer, &facts)
                });
                assert_eq!(stale.is_some(), ended, "{grow}, size={size}");
                let stepped = returned
                    .offset_by_int32_elements(MachineOperandView::Shared(&int32_literal(3)));
                let (place, step_work) = crate::instrumentation::measure_deterministic_work(|| {
                    known_place_in_a_sized_block(&state, &stepped, &facts)
                });
                let past = local(0)
                    .offset_by_int32_elements(MachineOperandView::Shared(&int32_literal(3)));
                assert_eq!(place, (!ended).then_some(past), "{grow}, size={size}");
                [use_work, step_work]
            });
            for kind in 0..2 {
                assert!(
                    samples
                        .iter()
                        .all(|work| work[kind] <= samples[0][kind] + 64),
                    "{grow}, ended={ended}: {samples:?}"
                );
            }
        }
    }
}

/// `exists k { result == a + k }` files the object of `a` for `result` when it
/// is assumed. Neither that nor a use visits other such facts, other names of
/// the pointer, or other objects that ended.
#[test]
fn a_pointer_somewhere_in_an_object_is_placed_without_visiting_others() {
    let start = |index: u64| {
        if index == 0 {
            SymbolicMemory::local_pointer("open_place")
        } else {
            Address::symbolic(Variable(997_300 + index))
        }
    };
    let somewhere = |result: &Address, index: u64| {
        let bound = crate::kernel::QuantifierBinder::of_height(0);
        let place =
            start(index).with_offset(crate::kernel::test_terms::int32_var_offset(*bound, 4));
        Proposition::Exists {
            name: "k".into(),
            var: bound,
            sort: Sort::INT32,
            body: Box::new(Proposition::condition_is(
                StoredConditionTerm::address_equal(result, &place),
                true,
            )),
        }
    };
    for grow in ["places", "aliases", "ended"] {
        for ended in [true, false] {
            let samples = [8u64, 32, 128].map(|size| {
                let _session = crate::kernel::VerificationSession::enter();
                let returned = Address::symbolic(Variable(997_000));
                let mut facts = PureFactContext::new();
                let mut memory = SymbolicMemory::new().with_block(start(0).base.clone(), 8u32);
                for index in 1..=size {
                    let other = Address::symbolic(Variable(997_000 + index));
                    match grow {
                        "places" => facts = facts.assume_proposition(somewhere(&other, index)),
                        "aliases" => {
                            facts = facts.assume_condition_field(
                                StoredConditionTerm::address_equal(&other, &returned),
                                true,
                            );
                        }
                        _ => {
                            let block =
                                SymbolicMemory::local_pointer(format!("open_{index}").as_str());
                            memory = memory
                                .with_block(block.base.clone(), 8u32)
                                .without_local_block(&block.base);
                        }
                    }
                }
                if ended {
                    memory = memory.without_local_block(&start(0).base);
                }
                let fact = somewhere(&returned, 0);
                let (facts, assume_work) =
                    crate::instrumentation::measure_deterministic_work(|| {
                        facts.assume_proposition(fact)
                    });
                let state = ExecutionState::new().with_memory(memory);
                let pointer = ProgramValue::typed_pointer(returned, ProgramType::Int32.ptr());
                let (stale, use_work) = crate::instrumentation::measure_deterministic_work(|| {
                    super::super::expression::freed_pointer_use(&state, &pointer, &facts)
                });
                assert_eq!(stale.is_some(), ended, "{grow}, size={size}");
                [assume_work, use_work]
            });
            for kind in 0..2 {
                assert!(
                    samples
                        .iter()
                        .all(|work| work[kind] <= samples[0][kind] + 64),
                    "{grow}, ended={ended}: {samples:?}"
                );
            }
        }
    }
}

/// A block that a fact places after another object, as `r + 1 == p` does, is
/// freed under a name written from that object. Whether a pointer to the object
/// lies in it is asked of that name, however many other blocks were freed so.
#[test]
fn a_pointer_beside_a_freed_block_is_placed_without_visiting_others() {
    let object = |index: u64| Address::symbolic(Variable(996_000 + index));
    for (at, bytes, stale) in [(4, 4, false), (-4, 4, true), (-4, 8, true), (-4, 2, false)] {
        let samples = [8u64, 32, 128].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let mut memory = SymbolicMemory::new();
            for index in 0..=size {
                let block = object(index).with_offset(AddressOffset::constant(at));
                memory = memory.with_possibly_freed_allocation((
                    block,
                    Some(AllocationSize::int32(int32_literal(bytes))),
                ));
            }
            let state = ExecutionState::new().with_memory(memory);
            let pointer = ProgramValue::typed_pointer(object(0), ProgramType::Int32.ptr());
            // The blocks are filed once on a path.
            state.memory().retain_freed_allocations(&facts);
            let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                super::super::expression::freed_pointer_use(&state, &pointer, &facts)
            });
            assert_eq!(found.is_some(), stale, "{at}, {bytes}, size={size}");
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "{at}, {bytes}: {samples:?}"
        );
    }
}
