use super::*;

#[test]
fn aliased_byte_output_lookup_ignores_unrelated_memory_and_alias_history() {
    let mut samples = Vec::new();
    for size in [8, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let (state, function, assumptions, word) = aliased_byte_output_fixture(size, true);
        let mut facts = ExecutionFacts::new();
        let mut budget = ExecutionBudget::new();
        budget.install_program_byte_order(ByteOrder::Little);
        let mut post_state = state.clone();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let produced = initialize_produced_memory(
                &state,
                &state,
                function.contract_interface(),
                &mut post_state,
                &assumptions,
                &mut budget,
                false,
            );
            post_state.complete_staged_memory();
            if let Ok(Ok((_, words, _))) = &produced {
                produced_word_equations(&post_state, words, &mut facts, &budget);
            }
            produced
        });
        result.unwrap().unwrap();
        assert!(post_state.memory().has_initialized_bytes_at(&word, 4));
        assert_eq!(facts.len(), 1);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] * 2 + 64),
        "{samples:?}"
    );
}

/// A pointer parameter's address. All of them share one block.
fn parameter_address(variable: u64) -> Address {
    Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(variable)),
    )
}

/// Work of one range check at `p`, with unwritten objects in other blocks and
/// at other parameters, and with equalities about `p` and about other pointers.
fn unwritten_overlap_work(elsewhere: u32, siblings: u32, chain: u32, unrelated: u32) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = parameter_address(990_000);
    let other = |start: u64, index: u32| parameter_address(start + u64::from(index));
    let mut memory = SymbolicMemory::new();
    for index in 0..elsewhere {
        let block = format!("local:unrelated-{index}");
        memory = memory
            .with_block(block.clone(), 4)
            .with_uninitialized_object(
                Address::new(AddressBase::Concrete(block), AddressOffset::constant(0)),
                4,
            );
    }
    for index in 0..=siblings {
        memory = memory.with_uninitialized_object(other(1_000_000, index), 4);
    }
    let equate = |facts: PureFactContext, left: &Address, right: &Address| {
        facts.assume_condition_field(StoredConditionTerm::address_equal(left, right), true)
    };
    let mut assumptions = PureFactContext::new();
    let mut previous = pointer.clone();
    for index in 0..chain {
        let next = other(1_100_000, index);
        assumptions = equate(assumptions, &previous, &next);
        previous = next;
    }
    for index in 0..unrelated {
        let (left, right) = (other(1_200_000, index), other(1_300_000, index));
        assumptions = equate(assumptions, &left, &right);
    }
    let range = MemoryRange::new_with_element_width(
        pointer,
        &KernelTerm::int32_literal(0),
        &KernelTerm::int32_literal(2),
        4,
    );
    let (meets, work) = crate::instrumentation::measure_deterministic_work(|| {
        super::unwritten_overlap::range_may_meet_unwritten_object(
            &memory,
            &range,
            None,
            &assumptions,
        )
    });
    assert!(!meets);
    work
}

/// A returned global beside unwritten parameters asks for its own owner once
/// and for each parameter's by an indexed lookup.
#[test]
fn returning_a_global_is_linear_in_the_unwritten_objects() {
    let work = |objects: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let owned = |at: Address| {
            let (first, end) = (KernelTerm::int32_literal(0), KernelTerm::int32_literal(1));
            MemoryRange::new_with_element_width(at, &first, &end, 4)
        };
        let range = owned(Address::new(
            AddressBase::Concrete("global:gg".into()),
            AddressOffset::constant(0),
        ));
        let mut memory = SymbolicMemory::new();
        let mut owners =
            ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range.clone()));
        for index in 0..objects {
            let object = parameter_address(1_000_000 + u64::from(index));
            memory = memory.with_uninitialized_object(object.clone(), 4);
            owners = owners.unchecked_with_fact(ResourceFact::own_memory(owned(object)));
        }
        let assumptions = PureFactContext::new();
        let (meets, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::unwritten_overlap::returned_range_may_meet_unwritten_object_elsewhere(
                &memory,
                [&ResourceContext::new(), &owners],
                &range,
                &assumptions,
            )
        });
        assert!(!meets);
        work
    };
    let work = [32, 64, 128].map(work);
    assert!(work[1] > work[0], "{work:?}");
    assert!(work[2] - work[1] <= 2 * (work[1] - work[0]) + 8, "{work:?}");
}

#[test]
fn unwritten_overlap_ignores_other_blocks_and_unrelated_equalities() {
    let small = unwritten_overlap_work(4, 1, 1, 4);
    for size in [32, 128, 512] {
        assert_eq!(unwritten_overlap_work(size, 1, 1, size), small, "{size}");
    }
}

#[test]
fn unwritten_overlap_is_linear_in_its_block_and_its_equality_chain() {
    for work in [
        [32, 64, 128].map(|size| unwritten_overlap_work(1, size, 1, 1)),
        [32, 64, 128].map(|size| unwritten_overlap_work(1, 1, size, 1)),
    ] {
        assert!(work[1] > work[0], "{work:?}");
        assert!(work[2] - work[1] <= 2 * (work[1] - work[0]) + 8, "{work:?}");
    }
}

#[derive(Clone, Copy, Debug)]
enum UnwrittenPlace {
    OtherParameter,
    ConstantIndex,
    SymbolicIndex,
}

/// Work of one read of `p[0]`, by the address's spelling alone and with the
/// facts. `objects` unwritten cells lie at other parameters or past `p[0]`.
fn unwritten_read_work(objects: u32, place: UnwrittenPlace, chain: u32) -> [usize; 2] {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = parameter_address(990_000);
    let mut memory = SymbolicMemory::new();
    let mut assumptions = PureFactContext::new();
    // Each other parameter's cell is owned by a clause of its own. Nothing
    // else says two parameters differ.
    let own = |at: &Address| {
        let (first, end) = (KernelTerm::int32_literal(0), KernelTerm::int32_literal(1));
        let cell = MemoryRange::new_with_element_width(at.clone(), &first, &end, 4);
        ResourceFact::own_memory(cell)
    };
    let mut clauses = ResourceContext::new().unchecked_with_fact(own(&pointer));
    for index in 1..=objects {
        let variable = Variable(1_000_000 + u64::from(index));
        let object = match place {
            UnwrittenPlace::OtherParameter => {
                let other = parameter_address(variable.0);
                clauses = clauses.unchecked_with_fact(own(&other));
                other
            }
            UnwrittenPlace::ConstantIndex => pointer.offset_by_bytes(index * 4),
            UnwrittenPlace::SymbolicIndex => {
                let index = crate::kernel::test_terms::int32_var(variable);
                assumptions = assumptions.assume_condition_field(
                    crate::kernel::test_terms::root_condition::signed_less_equal(
                        crate::kernel::test_terms::int32_literal(1),
                        index.clone(),
                    ),
                    true,
                );
                pointer.with_offset(AddressOffset::add(
                    pointer.offset.clone(),
                    crate::kernel::test_terms::scale_int32(index, 4),
                ))
            }
        };
        memory = memory.with_uninitialized_object(object, 4);
    }
    let mut previous = pointer.clone();
    for index in 0..chain {
        let next = parameter_address(1_100_000 + u64::from(index));
        assumptions = assumptions
            .assume_condition_field(StoredConditionTerm::address_equal(&previous, &next), true);
        previous = next;
    }
    let (spelled, before) = crate::instrumentation::measure_deterministic_work(|| {
        memory.may_read_uninitialized_object(&pointer, 4)
    });
    let authority = match place {
        UnwrittenPlace::OtherParameter => {
            clauses.designated_memory_read(&pointer, None, 4, &assumptions)
        }
        _ => false.into(),
    };
    let (meets, after) = crate::instrumentation::measure_deterministic_work(|| {
        super::read_may_meet_unwritten_object(&memory, &pointer, 4, authority, &assumptions)
    });
    assert!(!spelled && !meets);
    [before, after]
}

#[test]
fn reading_beside_unwritten_objects_asks_the_facts_once() {
    let added = |place| {
        [1, 8, 64, 512].map(|size| {
            let [before, after] = unwritten_read_work(size, place, 1);
            after - before
        })
    };
    let constant = added(UnwrittenPlace::ConstantIndex);
    let first = constant[0];
    assert!(constant.iter().all(|&work| work == first), "{constant:?}");
    // Another parameter's object is apart only because another clause owns it:
    // one lookup for each object, and no question to the facts.
    let elsewhere = added(UnwrittenPlace::OtherParameter);
    for (size, work) in [1, 8, 64, 512].into_iter().zip(elsewhere) {
        assert!(work <= first + size, "{elsewhere:?}");
    }
    // Only an object at a symbolic index of the same pointer asks for its
    // place, at a bounded cost for each.
    let symbolic = added(UnwrittenPlace::SymbolicIndex);
    for (size, work) in [1, 8, 64, 512].into_iter().zip(symbolic) {
        assert!(work <= first + 13 * size, "{symbolic:?}");
    }
    let [before, after] = unwritten_read_work(0, UnwrittenPlace::OtherParameter, 8);
    assert_eq!(before, after);
}

/// Work of asking whether a struct copy reads unwritten storage. The copy
/// reads `fields` members through a pointer equal to the one that names their
/// storage, beside `objects` unwritten cells of other pointers.
fn struct_copy_work(fields: u32, objects: u32, written: bool) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let (source, storage) = (parameter_address(990_000), parameter_address(990_001));
    let assumptions = PureFactContext::new()
        .assume_condition_field(StoredConditionTerm::address_equal(&source, &storage), true);
    let mut memory = SymbolicMemory::new().with_uninitialized_object(storage.clone(), fields * 4);
    for index in 0..objects {
        let other = parameter_address(1_000_000 + u64::from(index));
        memory = memory.with_uninitialized_object(other, 4);
    }
    // The last member decides, so a refusal visits every member too.
    for index in 0..fields - u32::from(!written) {
        let value = ProgramValue::int32_literal(1);
        memory = memory.store(storage.offset_by_bytes(index * 4), value);
    }
    let layout = AggregateLayout::new(
        fields * 4,
        4,
        (0..fields)
            .map(|index| AggregateField::new(format!("f{index}"), index * 4, ProgramType::Int32))
            .collect(),
    );
    let point = crate::kernel::program_point::PathLink::lookup_key();
    let (reads_unwritten, work) = crate::instrumentation::measure_deterministic_work(|| {
        super::super::call_initialization::aggregate_copy_meets_unwritten_storage(
            &memory,
            &point,
            &source,
            &layout,
            None,
            &assumptions,
        )
    });
    assert_eq!(reads_unwritten, !written);
    work
}

#[test]
fn a_struct_copy_check_is_linear_in_its_members() {
    for written in [true, false] {
        let members = [8, 16, 32, 64, 128].map(|fields| struct_copy_work(fields, 0, written));
        for sizes in members.windows(2) {
            assert!(sizes[1] <= 2 * sizes[0], "{members:?}");
        }
        let beside = [1, 8, 64, 512].map(|objects| struct_copy_work(8, objects, written));
        assert!(beside.iter().all(|work| *work == beside[0]), "{beside:?}");
    }
}

/// Work of `reads` reads of `p[0]` beside `objects` unwritten cells under
/// other pointers. The cells are apart because all are owned together, or by
/// one stated separation each. `by_clause` also gives the entry that permits
/// the read, so that entry decides.
fn separated_read_work(objects: u32, reads: u32, stated: bool, by_clause: bool) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = |variable: u64| {
        MemoryRange::new_with_element_width(
            parameter_address(variable),
            &KernelTerm::int32_literal(0),
            &KernelTerm::int32_literal(4),
            1,
        )
    };
    let read = cell(990_000);
    let mut memory = SymbolicMemory::new();
    let mut held = ResourceContext::new().unchecked_with_fact(if stated {
        ResourceFact::view_memory(read.clone())
    } else {
        ResourceFact::own_memory(read.clone())
    });
    let mut assumptions = PureFactContext::new();
    for index in 0..objects {
        let object = cell(1_000_000 + u64::from(index));
        memory = memory.with_uninitialized_object(object.base().clone(), 4);
        held = held.unchecked_with_fact(ResourceFact::own_memory(object.clone()));
        if stated {
            assumptions = assumptions.assume_proposition(Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(object)),
                right: Box::new(Resource::Memory(read.clone())),
            });
        }
    }
    if !stated && !by_clause {
        assumptions =
            assumptions.assume_proposition(Proposition::ResourceComposition(held.clone()));
    }
    let (meets, work) = crate::instrumentation::measure_deterministic_work(|| {
        (0..reads).any(|_| {
            let authority = if by_clause {
                held.designated_memory_read(read.base(), None, 4, &assumptions)
            } else {
                false.into()
            };
            super::read_may_meet_unwritten_object(&memory, read.base(), 4, authority, &assumptions)
        })
    });
    assert!(
        !meets,
        "{objects} objects, stated: {stated}, by clause: {by_clause}"
    );
    work
}

#[test]
fn reads_beside_separate_unwritten_objects_are_linear_in_both() {
    for (stated, by_clause) in [(false, false), (true, false), (false, true), (true, true)] {
        let work = |objects, reads| separated_read_work(objects, reads, stated, by_clause);
        let beside = [16, 32, 64, 128].map(|objects| work(objects, 4));
        let reads = [4, 8, 16, 32].map(|reads| work(16, reads));
        eprintln!("stated: {stated}, by clause: {by_clause}: {beside:?}, {reads:?}");
        for work in [beside, reads] {
            for sizes in work.windows(2) {
                assert!(
                    sizes[1] <= 2 * sizes[0] + 64,
                    "{stated}, {by_clause}: {work:?}"
                );
            }
        }
    }
}

/// `p[4 * index..4 * index + 3]`, claimed written.
fn claimed_piece(index: i32) -> MemoryRange {
    MemoryRange::new(
        parameter_address(990_000),
        &crate::kernel::test_terms::int32_literal(4 * index as u32),
        &crate::kernel::test_terms::int32_literal(4 * index as u32 + 3),
    )
    .claimed_written(true)
}

fn holding_claimed_pieces(count: i32) -> ExecutionState {
    let resources = (0..count).fold(ResourceContext::new(), |resources, index| {
        resources
            .try_compose_with_fact(
                ResourceFact::own_memory(claimed_piece(index)),
                &PureFactContext::new(),
            )
            .unwrap()
    });
    ExecutionState::new().with_resource_context(resources)
}

#[test]
fn a_written_claim_is_found_beside_any_number_over_the_same_base() {
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = holding_claimed_pieces(count);
        let assumptions = PureFactContext::new();
        let last = claimed_piece(count - 1);
        let past = claimed_piece(count);
        let ((held, missed), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                held_range_is_written(&state, &last, &assumptions),
                held_range_is_written(&state, &past, &assumptions),
            )
        });
        assert!(held && !missed);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 64),
        "{samples:?}"
    );
}

/// A range split by calls is followed piece by piece, a fixed number of them.
#[test]
fn a_range_held_in_written_pieces_is_followed_a_bounded_way() {
    let literal = crate::kernel::test_terms::int32_literal;
    let elements = |start: i32, end: i32| {
        MemoryRange::new(
            parameter_address(990_000),
            &literal(start as u32),
            &literal(end as u32),
        )
        .claimed_written(true)
    };
    let follow = |count: i32, unwritten: Option<i32>| {
        let _session = crate::kernel::VerificationSession::enter();
        let pieces = (0..count).map(|index| {
            ResourceFact::own_memory(
                elements(index, index + 1).claimed_written(unwritten != Some(index)),
            )
        });
        let resources = ResourceContext::new().unchecked_with_facts(pieces);
        let state = ExecutionState::new().with_resource_context(resources);
        crate::instrumentation::measure_deterministic_work(|| {
            held_range_is_written(&state, &elements(0, count), &PureFactContext::new())
        })
    };
    assert!(follow(1, None).0 && follow(3, None).0 && follow(8, None).0);
    for missing in 0..3 {
        assert!(!follow(3, Some(missing)).0, "{missing}");
    }
    let samples = [16, 64, 256, 1024].map(|count| {
        let (written, work) = follow(count, None);
        assert!(!written);
        work
    });
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn a_join_compares_only_the_clauses_an_arm_changed() {
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = holding_claimed_pieces(count);
        let assumptions = PureFactContext::new();
        let first = claimed_piece(0);
        let refolded = |claimed: bool| {
            let piece = ResourceFact::own_memory(first.clone().claimed_written(claimed));
            let resources = state
                .resources()
                .clone()
                .without_fact_incrementally(&piece, &assumptions)
                .unwrap()
                .try_compose_with_fact(piece, &assumptions)
                .unwrap();
            state.clone().with_resource_context(resources)
        };
        let (kept, dropped) = (refolded(true), refolded(false));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let joined = state.clone().with_claims_every_arm_makes(&[&state, &kept]);
            assert!(held_range_is_written(&joined, &first, &assumptions));
            // The clauses are equal; only what they claim differs.
            let joined = state
                .clone()
                .with_claims_every_arm_makes(&[&state, &dropped]);
            assert!(!held_range_is_written(&joined, &first, &assumptions));
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] * 2 + 64),
        "{samples:?}"
    );
}

/// One equality puts an object inside the element. Every read beside many
/// other unwritten objects still asks the facts once.
#[test]
fn reads_with_an_equality_inside_the_element_add_the_same_work_beside_any_objects() {
    let pointer = parameter_address(990_000);
    let inside = parameter_address(990_001);
    let samples = [1u32, 64, 512].map(|objects| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new().with_uninitialized_object(inside.clone(), 2);
        for index in 0..objects {
            let other = parameter_address(1_200_000 + u64::from(index));
            memory = memory.with_uninitialized_object(other, 4);
        }
        let assumptions = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&pointer.offset_by_bytes(2), &inside),
            true,
        );
        [1u32, 16].map(|reads| {
            crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..reads {
                    assert!(super::read_may_meet_unwritten_object(
                        &memory,
                        &pointer,
                        4,
                        false.into(),
                        &assumptions
                    ));
                }
            })
            .1
        })
    });
    for ([one, many], objects) in samples.into_iter().zip([1usize, 64, 512]) {
        assert!(one <= samples[0][0] + objects, "{samples:?}");
        assert!(many <= 16 * one, "{samples:?}");
    }
}

/// A call that consumes memory no range names drops each written record that
/// may lie in it, so the next such call finds none to visit.
#[test]
fn forgetting_writes_in_unnamed_memory_visits_each_record_once() {
    let unnamed = [MemoryRange::unnamed_footprint()];
    let named = [MemoryRange::new_with_element_width(
        parameter_address(990_000),
        &KernelTerm::int32_literal(0),
        &KernelTerm::int32_literal(1),
        4,
    )];
    let work = |records: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        for index in 0..records {
            let object = parameter_address(1_000_000 + u64::from(index));
            memory = memory
                .with_uninitialized_object(object.clone(), 4)
                .with_initialized_object(&object, 4);
        }
        let mut forget = |consumed: &[MemoryRange]| {
            let before = memory.clone();
            let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
                before.forgetting_writes_in_unnamed(consumed)
            });
            memory = after;
            work
        };
        [forget(&named), forget(&unnamed), forget(&unnamed)]
    };
    let small = work(8);
    for records in [32, 128, 512] {
        let [named, first, second] = work(records);
        assert_eq!(named, small[0], "{records}");
        assert!(
            first <= small[1] * (records as usize / 8) + 8,
            "{records}: {first}"
        );
        assert_eq!(second, small[2], "{records}");
    }
}

/// An unfold records what each folded child claims. The whole proof over C
/// source runs nightly, as
/// `unfolding_children_with_unwritten_parts_scales_near_linearly`.
#[test]
fn opening_children_that_hold_unwritten_bytes_is_linear_in_them() {
    let definitions = [CompositeResourceDefinition::new(
        "raw",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![uninitialized_cell_spec()],
        vec![],
    )];
    let assumptions = PureFactContext::new();
    let work = |children: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let addresses = (0..children).map(|index| parameter_address(1_000_000 + index));
        let children: Vec<_> = addresses
            .clone()
            .map(|address| {
                ResourceFact::own(Resource::Composite {
                    name: "raw".into(),
                    arguments: vec![crate::kernel::test_terms::int32_pointer(address).into()]
                        .into(),
                })
            })
            .collect();
        let state = ExecutionState::new().with_resource_context(
            ResourceContext::new().unchecked_with_facts(children.iter().cloned()),
        );
        let (opened, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::call_initialization::with_folded_body_initialization(
                state,
                children.iter(),
                &definitions,
                &assumptions,
            )
        });
        for address in addresses {
            assert!(opened.memory().may_read_uninitialized_object(&address, 4));
        }
        work
    };
    let samples = [8, 32, 128].map(work);
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

/// A call drops what the caller wrote in the memory it consumes, by one lookup
/// for each range and none for any other object the caller wrote.
#[test]
fn a_call_forgets_writes_in_what_it_consumes_without_visiting_others() {
    let work = |taken: u64, others: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let object = |index| parameter_address(2_000_000 + index);
        let mut memory = SymbolicMemory::new();
        for index in 0..taken + others {
            memory = memory
                .with_uninitialized_object(object(index), 4)
                .with_initialized_object(&object(index), 4);
        }
        let consumed = (0..taken)
            .map(|index| {
                MemoryRange::new_with_element_width(
                    object(index),
                    &KernelTerm::int32_literal(0),
                    &KernelTerm::int32_literal(1),
                    4,
                )
            })
            .collect::<Vec<_>>();
        let edge = |handed_over: Option<&HandedOverBytes>| {
            let before = memory.clone();
            crate::instrumentation::measure_deterministic_work(|| {
                before.with_bounded_call_memory_havoc(
                    crate::kernel::Variable(3_000_000),
                    &consumed,
                    &assumptions,
                    None,
                    None,
                    handed_over,
                    None,
                )
            })
        };
        let (_, plain) = edge(None);
        let (after, forgetting) = edge(with_consumed_bytes(None, &consumed, false).as_ref());
        for index in 0..taken + others {
            assert_eq!(
                after.has_initialized_bytes_at(&object(index), 4),
                index >= taken
            );
        }
        forgetting - plain
    };
    let one = work(1, 0);
    for size in [16, 128, 512] {
        assert!(work(1, size) <= one + 2, "{size}");
        assert!(work(size, 0) <= one * size as usize, "{size}");
    }
}
