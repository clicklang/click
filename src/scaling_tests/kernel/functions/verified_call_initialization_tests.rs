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
                &ResourceContext::new(),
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

/// Without an equality about the pointer itself, the objects of every other
/// parameter are left out by the index on their root pointers.
#[test]
fn unwritten_overlap_ignores_objects_under_unrelated_parameters() {
    for unrelated in [0, 4] {
        let small = unwritten_overlap_work(1, 1, 0, unrelated);
        for size in [8, 32, 128, 512] {
            assert_eq!(
                unwritten_overlap_work(1, size, 0, unrelated),
                small,
                "{size}"
            );
        }
    }
}

#[test]
fn unwritten_overlap_is_linear_in_its_equality_chain_alone() {
    let block = [32, 64, 128].map(|size| unwritten_overlap_work(1, size, 1, 1));
    assert!(block.iter().all(|work| *work == block[0]), "{block:?}");
    let work = [32, 64, 128].map(|size| unwritten_overlap_work(1, 1, size, 1));
    assert!(work[1] > work[0], "{work:?}");
    assert!(work[2] - work[1] <= 2 * (work[1] - work[0]) + 8, "{work:?}");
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
    // The walk of the objects itself, which the read below repeats once.
    let (spelled, before) = crate::instrumentation::measure_deterministic_work(|| {
        memory.any_unwritten_object_meets(&pointer, 4, |_, _, by_spelling| by_spelling)
    });
    assert_eq!(memory.may_read_uninitialized_object(&pointer, 4), spelled);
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

/// By the address's spelling alone, a read looks up only the parts of its own
/// sum, whichever pointers the unwritten objects are under.
#[test]
fn a_read_by_spelling_ignores_unwritten_objects_it_is_not_computed_from() {
    let mut samples = Vec::new();
    for objects in [1, 8, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = parameter_address(990_000);
        let mut memory = SymbolicMemory::new();
        for index in 1..=objects {
            memory = memory
                .with_uninitialized_object(parameter_address(1_000_000 + u64::from(index)), 4)
                .with_uninitialized_object(pointer.offset_by_bytes(index * 4), 4);
        }
        let ((before, inside), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                memory.may_read_uninitialized_object(&pointer, 4),
                memory.may_read_uninitialized_object(&pointer.offset_by_bytes(4), 4),
            )
        });
        assert!(!before && inside);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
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

/// A call that borrows `count` pieces, every other one written, visits each
/// once and gives back a bounded number of windows, all of them written.
#[test]
fn borrowing_many_pieces_visits_each_once() {
    let samples = [8, 32, 128, 512].map(|count: i32| {
        let _session = crate::kernel::VerificationSession::enter();
        let base = parameter_address(995_000);
        let literal = |value: i32| crate::kernel::test_terms::int32_literal(value as u32);
        let range =
            |start: i32, end: i32| MemoryRange::new(base.clone(), &literal(start), &literal(end));
        let pieces = (0..count)
            .map(|index| {
                ResourceFact::own_memory(range(index, index + 1).claimed_written(index % 2 == 0))
            })
            .collect::<Vec<_>>();
        let whole = ResourceFact::own_memory(range(0, count));
        let assumptions = PureFactContext::new();
        let (borrowed, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::primitives::borrowed_with_claims_of_pieces(
                &whole,
                pieces.iter(),
                &assumptions,
            )
        });
        let borrowed = borrowed.expect("some pieces are written");
        let windows = borrowed.memory_range().unwrap().claimed_windows();
        let windows = windows.map(ResourceFact::own_memory).collect::<Vec<_>>();
        assert!((1..=4).contains(&windows.len()), "{windows:?}");
        assert!(
            windows
                .iter()
                .all(|window| pieces.iter().step_by(2).any(|piece| piece == window))
        );
        work / count as usize
    });
    assert!(
        samples.iter().all(|&each| each <= samples[0] + 1),
        "{samples:?}"
    );
}

/// `p[0..12]` in three written pieces, the middle one held as `(p + i)[0..count]`
/// with `i` the constant 3, beside `unrelated` clauses and unwritten objects over
/// other parameters. Answers by the clauses alone, and as a `fold` would.
fn moving_piece_is_written(unrelated: u32, count: i32, claimed: bool) -> ([bool; 2], usize) {
    let _session = crate::kernel::VerificationSession::enter();
    let literal = |value: i32| crate::kernel::test_terms::int32_literal(value as u32);
    let base = parameter_address(990_000);
    let whole = MemoryRange::new(base.clone(), &literal(0), &literal(12)).claimed_written(true);
    let piece = |start: i32, end: i32| {
        MemoryRange::new(base.clone(), &literal(start), &literal(end)).claimed_written(true)
    };
    let moving = MemoryRange::new(base.offset_by_bytes(3 * 4), &literal(0), &literal(count));
    let others = (0..unrelated).map(|index| {
        MemoryRange::new(
            parameter_address(1_000_000 + u64::from(index)),
            &literal(0),
            &literal(2),
        )
    });
    let resources = ResourceContext::new().unchecked_with_facts(
        [
            piece(0, 3),
            moving.claimed_written(claimed),
            piece(3 + count.max(0), 12),
        ]
        .into_iter()
        .chain(others)
        .map(ResourceFact::own_memory),
    );
    // Under an unwritten object, so only the clauses can say what is written.
    let mut memory = SymbolicMemory::new().with_uninitialized_object(base, 48);
    for index in 0..unrelated {
        memory =
            memory.with_uninitialized_object(parameter_address(1_000_000 + u64::from(index)), 8);
    }
    let state = ExecutionState::new()
        .with_resource_context(resources)
        .with_memory(memory);
    let assumptions = PureFactContext::new();
    crate::instrumentation::measure_deterministic_work(|| {
        [
            held_range_is_written(&state, &whole, &assumptions),
            clause_can_be_folded_as_written(&state, &whole, &[], &assumptions),
        ]
    })
}

/// A loop body leaves such pieces at its back edge.
#[test]
fn a_moving_piece_is_followed_beside_any_number_of_other_clauses() {
    for count in [1, 2, 5] {
        assert_eq!(moving_piece_is_written(2, count, true).0, [true; 2]);
        assert_eq!(moving_piece_is_written(2, count, false).0, [false; 2]);
    }
    // An empty piece ends where it starts; one of negative length shows nothing.
    assert_eq!(moving_piece_is_written(2, 0, false).0, [true; 2]);
    let samples = [8, 32, 128, 512].map(|unrelated| moving_piece_is_written(unrelated, 2, true).1);
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 64),
        "{samples:?}"
    );
}

/// The loop head holds `p[count]` and `count` bytes before it as unwritten,
/// each an object of its own. A pass that marks all of those again under other
/// extents adds nothing; one that also leaves `p[count + 1]` unwritten does,
/// although the range it lies in already had unwritten bytes.
#[test]
fn a_pass_answers_for_each_byte_it_leaves_unwritten() {
    let literal = |value: u32| crate::kernel::test_terms::int32_literal(value);
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = parameter_address(990_000);
        let at = |index: u32| base.offset_by_bytes(index);
        let whole =
            MemoryRange::new_with_element_width(base.clone(), &literal(0), &literal(count + 8), 1);
        let head = (0..=count).fold(SymbolicMemory::new(), |memory, index| {
            memory.with_uninitialized_object(at(index), 1)
        });
        let pass = (0..count / 2).fold(head.clone(), |memory, index| {
            memory.with_uninitialized_object(at(index * 2), 2)
        });
        let pass = (0..count / 4).fold(pass, |memory, index| {
            memory.with_uninitialized_object(at(index * 4 + 1), 3)
        });
        let more = pass.clone().with_uninitialized_object(at(count + 1), 1);
        let state = |memory: SymbolicMemory| {
            ExecutionState::new()
                .with_resource_context(
                    ResourceContext::new()
                        .unchecked_with_facts([ResourceFact::own_memory(whole.clone())]),
                )
                .with_memory(memory)
        };
        let (head, pass, more) = (state(head), state(pass), state(more));
        let assumptions = PureFactContext::new();
        let (answers, work) = crate::instrumentation::measure_deterministic_work(|| {
            [&pass, &more].map(|end| new_marks_touch_only_folded_memory(&head, end, &assumptions))
        });
        assert_eq!(answers, [true, false], "{count}");
        samples.push((count as usize, work));
    }
    assert!(
        samples
            .iter()
            .all(|(count, work)| *work <= count * 12 + 256),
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
            // An interface join keeps the clause and drops the claim alone.
            for (other, claimed) in [(&kept, true), (&dropped, false)] {
                let common = state.resources().clone();
                let common = common.without_claims_only_of(state.resources(), other.resources());
                let joined = state.clone().with_resource_context(common);
                assert_eq!(
                    held_range_is_written(&joined, &first, &assumptions),
                    claimed
                );
                assert!(held_range_is_written(
                    &joined,
                    &claimed_piece(1),
                    &assumptions
                ));
            }
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] * 2 + 64),
        "{samples:?}"
    );
}

/// Two arms own one range, one of them in three pieces, beside `count` other
/// ranges, over the same base or over their own.
#[test]
fn a_join_names_a_split_range_alike_beside_any_number_of_others() {
    let literal = |value: i32| crate::kernel::test_terms::int32_literal(value as u32);
    let range = |base: u64, start: i32, end: i32| {
        MemoryRange::new(parameter_address(base), &literal(start), &literal(end))
    };
    for same_base in [false, true] {
        let mut samples = Vec::new();
        for count in [4, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let assumptions = PureFactContext::new();
            let own = |base, start, end| ResourceFact::own_memory(range(base, start, end));
            let others = (1..=count).map(|index| {
                let base = if same_base {
                    980_000
                } else {
                    980_000 + index as u64
                };
                own(base, 10 * index, 10 * index + 3)
            });
            let others = ResourceContext::new().unchecked_with_facts(others);
            let split = [own(980_000, 0, 1), own(980_000, 1, 2), own(980_000, 2, 3)];
            let whole = others.clone().unchecked_with_facts([own(980_000, 0, 3)]);
            let pieces = others.unchecked_with_facts(split.clone());
            assert_eq!(pieces.exact_count(&own(980_000, 0, 3)), 0);
            let facts = [own(980_000, 0, 3)].into_iter().chain(split);
            let facts = facts.collect::<Vec<_>>();
            let (joined, work) = crate::instrumentation::measure_deterministic_work(|| {
                pieces
                    .with_pieces_joined_beside(facts.iter(), &assumptions)
                    .restated_as(&whole, facts.iter(), &assumptions)
            });
            assert_eq!(joined.exact_count(&own(980_000, 0, 3)), 1);
            samples.push(work);
        }
        assert!(
            samples.iter().all(|&work| work <= samples[0] * 2 + 64),
            "same base {same_base}: {samples:?}"
        );
    }
}

/// Opening one held resource drops its own view, beside `count` others.
#[test]
fn opening_a_body_drops_only_the_views_projected_from_it() {
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let member = ResourceFact::own(Resource::Composite {
            name: "buffer".to_owned(),
            arguments: ResourceArguments::default(),
        });
        let others = (1..=count).map(|index| ResourceFact::view_memory(claimed_piece(index)));
        let resources = ResourceContext::new()
            .unchecked_with_facts(others)
            .unchecked_with_fact(member.clone());
        let occurrence = resources.first_exact_occurrence(&member).unwrap();
        let projected = ResourceFact::view_memory(claimed_piece(0));
        let resources = resources.unchecked_with_supported_facts_from_occurrence(
            occurrence,
            &member,
            [projected],
        );
        let views = |resources: &ResourceContext| {
            let ranges = resources.iter().filter_map(ResourceFact::memory_range);
            ranges.count()
        };
        assert_eq!(views(&resources), count as usize + 1);
        let (opened, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources.without_views_an_open_body_supplies(&member, [], &PureFactContext::new())
        });
        assert_eq!(views(&opened), count as usize);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

/// Work of one read of `p[0]` and one call lent `p[0..n]`, beside `objects`
/// unwritten ranges of unknown length under other pointers, each held with
/// `beside` more clauses of its own pointer.
fn unknown_length_work(objects: u32, beside: u32) -> [usize; 2] {
    let _session = crate::kernel::VerificationSession::enter();
    let length = crate::kernel::test_terms::int32_var(Variable(980_000));
    let range = |base: &Address, start: u32, end: &KernelTerm| {
        let start = KernelTerm::int32_literal(start);
        MemoryRange::new_with_element_width(base.clone(), &start, end, 1)
    };
    let lent = range(&parameter_address(990_000), 0, &length);
    let first = range(
        &parameter_address(990_001),
        0,
        &KernelTerm::int32_literal(4),
    );
    let mut memory = SymbolicMemory::new();
    let mut starts = Vec::new();
    let mut held = ResourceContext::new()
        .unchecked_with_fact(ResourceFact::own_memory(lent.clone()))
        .unchecked_with_fact(ResourceFact::own_memory(first.clone()));
    for index in 0..objects {
        let object = parameter_address(1_000_000 + u64::from(index));
        starts.push(object.clone());
        memory = memory
            .with_uninitialized_object(object.clone(), SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN);
        held = held.unchecked_with_fact(ResourceFact::own_memory(range(&object, 0, &length)));
        for cell in 0..beside {
            let end = KernelTerm::int32_literal(1_001 + 2 * cell);
            let cell = range(&object, 1_000 + 2 * cell, &end);
            held = held.unchecked_with_fact(ResourceFact::own_memory(cell));
        }
    }
    let held = held.recording_unwritten_holdings(starts);
    let assumptions = PureFactContext::new();
    // A pointer with many clauses is left undecided, at no greater cost.
    let undecided = beside >= 4;
    let (meets, read) = crate::instrumentation::measure_deterministic_work(|| {
        let authority = held.designated_memory_read(first.base(), None, 4, &assumptions);
        super::read_may_meet_unwritten_object(&memory, first.base(), 4, authority, &assumptions)
    });
    assert_eq!(meets, undecided, "read, {objects} objects, {beside} beside");
    let (meets, call) = crate::instrumentation::measure_deterministic_work(|| {
        super::super::unwritten_overlap::input_may_meet_unwritten_object(
            &memory,
            &lent,
            &held,
            &assumptions,
        )
    });
    assert_eq!(meets, undecided, "call, {objects} objects, {beside} beside");
    [read, call]
}

#[test]
fn unwritten_ranges_of_unknown_length_are_checked_by_their_own_clauses() {
    let objects = [16, 32, 64, 128].map(|objects| unknown_length_work(objects, 0));
    for sizes in objects.windows(2) {
        for (before, after) in sizes[0].iter().zip(sizes[1]) {
            assert!(after <= 2 * before + 64, "{objects:?}");
        }
    }
    let crowded = [8, 16, 32, 64].map(|beside| unknown_length_work(1, beside));
    assert!(
        crowded.iter().all(|work| *work == crowded[0]),
        "{crowded:?}"
    );
}

/// Work of one read beside a buffer whose unwritten rest, from the fourth byte
/// on, is held by one owner with its start, and of asking whether a range is
/// all of that rest, among `unrelated` facts and objects of each kind.
fn stated_length_work(unrelated: u32) -> [usize; 2] {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = |index: u64| crate::kernel::test_terms::int32_var(Variable(index));
    let range = |base: &Address, end: &KernelTerm| {
        MemoryRange::new_with_element_width(base.clone(), &KernelTerm::int32_literal(0), end, 1)
    };
    let (length, four) = (variable(980_000), KernelTerm::int32_literal(4));
    let buffer = range(&parameter_address(990_000), &length);
    let cell = range(&parameter_address(990_001), &four);
    let unknown = SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN;
    let mut memory =
        SymbolicMemory::new().with_uninitialized_object(buffer.base().offset_by_bytes(4), unknown);
    let mut starts = vec![buffer.base().offset_by_bytes(4)];
    let mut held = ResourceContext::new()
        .unchecked_with_fact(ResourceFact::own_memory(buffer.clone()))
        .unchecked_with_fact(ResourceFact::own_memory(cell.clone()));
    let at_most = |left: &KernelTerm, right: &KernelTerm| {
        crate::kernel::test_terms::root_condition::signed_less_equal(left.clone(), right.clone())
    };
    let mut assumptions = PureFactContext::new().assume_condition(at_most(&four, &length), true);
    for index in 0..u64::from(unrelated) {
        let other = range(
            &parameter_address(1_000_000 + index),
            &variable(2_000_000 + index),
        );
        memory = memory.with_uninitialized_object(other.base().clone(), unknown);
        starts.push(other.base().clone());
        assumptions =
            assumptions.assume_condition(at_most(&four, &variable(2_000_000 + index)), true);
        held = held.unchecked_with_fact(ResourceFact::own_memory(other));
    }
    let held = held.recording_unwritten_holdings(starts);
    let (meets, read) = crate::instrumentation::measure_deterministic_work(|| {
        let authority = held.designated_memory_read(cell.base(), None, 4, &assumptions);
        super::read_may_meet_unwritten_object(&memory, cell.base(), 4, authority, &assumptions)
    });
    assert!(!meets, "{unrelated} unrelated");

    let start = buffer.base().offset_by_bytes(4);
    let four = KernelTerm::int32_literal(4);
    let rest = MemoryRange::new_with_element_width(buffer.base().clone(), &four, &length, 1);
    let (holds, returned) = crate::instrumentation::measure_deterministic_work(|| {
        held.whole_unwritten_clause(&start, &rest).is_some()
            && held.unwritten_clause_supplies(&start, &buffer, &assumptions)
            && held.whole_unwritten_clause(&start, &cell).is_none()
            && !held.unwritten_clause_supplies(&start, &cell, &assumptions)
    });
    assert!(holds, "{unrelated} unrelated");
    [read, returned]
}

#[test]
fn a_length_only_the_facts_bound_is_checked_by_direct_lookups() {
    let samples = [16, 32, 64, 128].map(stated_length_work);
    for sizes in samples.windows(2) {
        // A read asks about each unwritten object once.
        assert!(sizes[1][0] <= 2 * sizes[0][0] + 64, "{samples:?}");
        assert!(sizes[1][1] <= sizes[0][1] + 16, "{samples:?}");
    }
}

/// Work of recording what is held as a call leaves a range unwritten, and of
/// joining that with an arm that made no such call, among `unrelated` clauses
/// and as many ranges recorded before.
fn recorded_holdings_work(unrelated: u32) -> [usize; 2] {
    let _session = crate::kernel::VerificationSession::enter();
    let zero = KernelTerm::int32_literal(0);
    let length = crate::kernel::test_terms::int32_var(Variable(980_000));
    let mut held = ResourceContext::new();
    let mut starts = Vec::new();
    for index in 0..u64::from(unrelated) {
        let base = parameter_address(1_000_000 + index);
        let range = MemoryRange::new_with_element_width(base.clone(), &zero, &length, 1);
        held = held.unchecked_with_fact(ResourceFact::own_memory(range));
        starts.push(base);
    }
    let before = held.recording_unwritten_holdings(starts);
    // The flat list that some callers ask for is not copied with a record.
    assert_eq!(before.facts().len(), unrelated as usize);
    let object = parameter_address(990_000);
    let (returned, call) = crate::instrumentation::measure_deterministic_work(|| {
        let after = before
            .clone()
            .recording_unwritten_holdings(vec![object.clone()]);
        let mut returned = before.clone();
        returned.retake_unwritten_holdings(&before, &after);
        returned
    });
    assert!(returned.shares_storage_with(&before));
    assert!(returned.held_when_unwritten().contains_key(&object));
    let (joined, join) = crate::instrumentation::measure_deterministic_work(|| {
        let mut joined = before.clone();
        joined.join_unwritten_holdings(&returned);
        joined
    });
    assert!(joined.shares_storage_with(&before));
    assert!(joined.held_when_unwritten().contains_key(&object));
    [call, join]
}

#[test]
fn recording_what_is_held_beside_an_unwritten_range_copies_no_facts() {
    let samples = [16, 64, 256, 1_024].map(recorded_holdings_work);
    for sizes in samples.windows(2) {
        for (before, after) in sizes[0].iter().zip(sizes[1]) {
            // One path of a balanced map, which grows by a level or two.
            assert!(after <= before + 64, "{samples:?}");
        }
    }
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

/// What the caller still holds stays written across calls that take memory no
/// clause names. Each record is placed once; a later call visits only what
/// changed since.
#[test]
fn keeping_held_writes_across_unnamed_memory_places_each_record_once() {
    let unnamed = [MemoryRange::unnamed_footprint()];
    let work = |records: u32, of_unknown_size: bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let parameter = crate::kernel::TypeParameterName::intern("HeldWhole");
        let whole = ProgramType::Parameter(parameter);
        let width = if of_unknown_size {
            parameter.cell_width()
        } else {
            4
        };
        let object = |index: u32| {
            if of_unknown_size {
                SymbolicMemory::local_pointer(format!("held_whole_{index}"))
            } else {
                parameter_address(1_000_000 + u64::from(index))
            }
        };
        let written = |memory: SymbolicMemory, index: u32| {
            let object = object(index);
            let memory = if of_unknown_size {
                memory.with_declared_scalar_block(object.base.clone(), width, whole)
            } else {
                memory.with_uninitialized_object(object.clone(), width)
            };
            memory.with_initialized_object(&object, width)
        };
        let mut memory = (0..records).fold(SymbolicMemory::new(), written);
        let held = (0..=records).map(|index| {
            ResourceFact::own_memory(if of_unknown_size {
                MemoryRange::access(object(index), whole)
            } else {
                MemoryRange::new_with_element_width(
                    object(index),
                    &KernelTerm::int32_literal(0),
                    &KernelTerm::int32_literal(1),
                    width,
                )
            })
        });
        let kept = super::call_kept_ownership(
            &ResourceContext::new().unchecked_with_facts(held.collect::<Vec<_>>()),
            &Arc::from([]),
            &assumptions,
        );
        let forget = |memory: &mut SymbolicMemory| {
            crate::instrumentation::measure_deterministic_work(|| {
                memory.forget_written_ranges(unnamed.iter(), Some(&kept), &assumptions)
            })
        };
        let first = forget(&mut memory);
        let again = forget(&mut memory);
        // One more held record, and one that is given away.
        memory = written(memory, records);
        memory = written(memory, records + 1);
        let changed = forget(&mut memory);
        assert!(!first.0 && !again.0 && changed.0);
        assert!(memory.has_initialized_bytes_under(&object(0), width, &assumptions));
        assert!(memory.has_initialized_bytes_under(&object(records), width, &assumptions));
        assert!(!memory.has_initialized_bytes_under(&object(records + 1), width, &assumptions));
        [first.1, again.1, changed.1]
    };
    for of_unknown_size in [false, true] {
        let small = work(8, of_unknown_size);
        for records in [32, 128, 512] {
            let [first, again, changed] = work(records, of_unknown_size);
            assert!(
                first <= small[0] * (records as usize / 8) + 64,
                "{records}: {first}, {small:?}"
            );
            // One path of a balanced map, which grows by a level or two.
            assert!(again <= small[1] + 64, "{records}: {again}, {small:?}");
            assert!(changed <= small[2] + 64, "{records}: {changed}, {small:?}");
        }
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

/// A call that returns folded bodies records the clauses of each, also those
/// folded inside another. It opens a definition once on the way down, so a
/// recursive body costs no more than its first level.
#[test]
fn recording_the_bodies_a_call_returns_is_linear_in_their_clauses() {
    let parameter = || vec![program_parameter("p", ProgramType::Int32.ptr())];
    let folded = |name: &str| {
        ResourceSpec::composite(
            ResourceAccessMode::Own,
            name.into(),
            vec![crate::kernel::program_expression::variable("p")],
            vec![ProgramType::Int32.ptr()],
        )
    };
    let nest = |depth: u64| {
        (0..depth)
            .map(|level| {
                // The last level folds the first again.
                let inner = format!("level{:04}", (level + 1) % depth);
                CompositeResourceDefinition::new(
                    format!("level{level:04}"),
                    parameter(),
                    None,
                    false,
                    vec![folded(&inner)],
                    vec![],
                )
            })
            .collect::<Vec<_>>()
    };
    let work = |bodies: u64, depth: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let definitions = nest(depth);
        let owners: Vec<_> = (0..bodies)
            .map(|index| {
                ResourceFact::own(Resource::Composite {
                    name: "level0000".into(),
                    arguments: vec![
                        crate::kernel::test_terms::int32_pointer(parameter_address(
                            1_000_000 + index,
                        ))
                        .into(),
                    ]
                    .into(),
                })
            })
            .collect();
        let state = ExecutionState::new().with_resource_context(
            ResourceContext::new().unchecked_with_facts(owners.iter().cloned()),
        );
        let assumptions = PureFactContext::new();
        crate::instrumentation::measure_deterministic_work(|| {
            super::call_initialization::with_returned_body_initialization(
                state,
                owners.iter(),
                &definitions,
                &assumptions,
            )
        })
        .1
    };
    for samples in [
        [8, 32, 128].map(|bodies| work(bodies, 2)),
        [8, 32, 128].map(|depth| work(2, depth)),
    ] {
        for pair in samples.windows(2) {
            assert!(pair[1] > pair[0] && pair[1] <= pair[0] * 5, "{samples:?}");
        }
    }
}

/// A body that states no fact is assembled from its own pieces, whatever else
/// is held. Comparing two contexts asks this once for each folded resource.
#[test]
fn assembling_a_body_with_no_fact_ignores_what_else_is_held() {
    let definitions = [CompositeResourceDefinition::new(
        "raw",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![uninitialized_cell_spec()],
        vec![],
    )];
    let samples = [8, 32, 128, 512].map(|unrelated: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let cell = |index| {
            ResourceFact::own_memory(MemoryRange::new(
                parameter_address(1_000_000 + index),
                &KernelTerm::int32_literal(0),
                &KernelTerm::int32_literal(1),
            ))
        };
        let held = ResourceContext::new().unchecked_with_facts((0..unrelated).map(cell));
        let address = crate::kernel::test_terms::int32_pointer(parameter_address(1_000_000));
        let composite = ResourceFact::own(Resource::Composite {
            name: "raw".into(),
            arguments: vec![address.into()].into(),
        });
        let state = ExecutionState::new();
        let (holds, work) = crate::instrumentation::measure_deterministic_work(|| {
            assembled_composite_body_facts_hold(
                &composite,
                &definitions,
                &state.program_point(),
                &held,
                &assumptions,
            )
        });
        assert!(holds);
        work
    });
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}

/// Marking the static objects a call took follows the ranges it took, not the
/// other objects or equalities of the program.
#[test]
fn marking_taken_statics_ignores_other_objects_and_equalities() {
    let block = |name: String| Address::new(name.as_str().into(), AddressOffset::constant(0));
    let work = |others: u32, taken: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        let mut assumptions = PureFactContext::new();
        for index in 0..others + taken {
            memory = memory.with_block(format!("global:object-{index}"), 4);
            assumptions = assumptions.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &parameter_address(1_000_000 + u64::from(index)),
                    &parameter_address(1_100_000 + u64::from(index)),
                ),
                true,
            );
        }
        let ranges: Vec<_> = (0..taken)
            .map(|index| {
                MemoryRange::new_with_element_width(
                    block(format!("global:object-{index}")),
                    &KernelTerm::int32_literal(0),
                    &KernelTerm::int32_literal(1),
                    4,
                )
            })
            .collect();
        let (memory, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut memory = memory;
            for object in taken_static_objects(&ranges, &assumptions) {
                memory.require_read_authority_for_static(&object);
            }
            memory
        });
        for index in 0..others + taken {
            let object = block(format!("global:object-{index}"));
            assert_eq!(
                memory.requires_explicit_read_authority(&object),
                index < taken
            );
        }
        work
    };
    let one = work(0, 1);
    for others in [16, 128, 1024] {
        assert_eq!(work(others, 1), one, "{others}");
    }
    for taken in [16, 128] {
        assert!(work(0, taken) <= one * taken as usize, "{taken}");
    }
}

/// Following compared addresses from a taken pointer to a static object visits
/// that pointer's own comparisons only, and so does following stated equal
/// pointers, each of which is one more name to start from.
#[test]
fn marking_statics_at_compared_addresses_follows_their_own_chain() {
    let object = |index: u32| {
        let name = format!("global:object-{index}");
        Address::new(name.as_str().into(), AddressOffset::constant(0))
    };
    let work = |equal_pointers: bool, others: u32, chain: u32| {
        let compared = |left: Address, right: Address| {
            if equal_pointers {
                StoredConditionTerm::address_equal(&left, &right)
            } else {
                crate::kernel::eval::program_pointer_comparison_condition(left, right)
            }
        };
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        let mut assumptions = PureFactContext::new();
        let parameter = |index: u32| parameter_address(1_200_000 + u64::from(index));
        for index in 0..=others {
            memory = memory.with_block(format!("global:object-{index}"), 4);
        }
        for index in 1..=others {
            let condition = compared(parameter(10_000 + index), object(index));
            assumptions = assumptions.assume_condition_field(condition, true);
        }
        for index in 0..chain {
            let next = if index + 1 == chain {
                object(0)
            } else {
                parameter(index + 1)
            };
            let condition = compared(parameter(index), next);
            assumptions = assumptions.assume_condition_field(condition, true);
        }
        let (first, end) = (KernelTerm::int32_literal(0), KernelTerm::int32_literal(1));
        let range = MemoryRange::new_with_element_width(parameter(0), &first, &end, 4);
        let (memory, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut memory = memory;
            for object in taken_static_objects(&[range], &assumptions) {
                memory.require_read_authority_for_static(&object);
            }
            memory
        });
        for index in 0..=others {
            assert_eq!(
                memory.requires_explicit_read_authority(&object(index)),
                index == 0
            );
        }
        work
    };
    for equal_pointers in [false, true] {
        let one = work(equal_pointers, 0, 1);
        for others in [16, 128, 1024] {
            assert_eq!(work(equal_pointers, others, 1), one, "{others}");
        }
        for chain in [16, 128] {
            let work = work(equal_pointers, 0, chain);
            assert!(work <= one * chain as usize, "{chain}: {work}, one: {one}");
        }
    }
}

/// A read finds the local storage a fact about a neighbouring address puts it
/// in. It visits the equalities on its own pointer's line, and no others.
#[test]
fn reading_storage_named_by_a_neighbour_visits_only_its_own_line() {
    // A call's result; a parameter never points at a local.
    let pointer = Address::symbolic(Variable(990_000));
    let work = |nearby: u32, elsewhere: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let buffer = AddressBase::from("local:buffer");
        let at = |offset| Address::new(buffer.clone(), AddressOffset::constant(offset));
        let state =
            ExecutionState::new().with_memory(SymbolicMemory::new().with_block("local:buffer", 4));
        let equal = |assumptions: PureFactContext, left: &Address, right: &Address| {
            assumptions
                .assume_condition_field(StoredConditionTerm::address_equal(left, right), true)
        };
        let mut assumptions = equal(PureFactContext::new(), &pointer.offset_by_bytes(2), &at(2));
        for index in 0..nearby {
            let other = parameter_address(1_000_000 + u64::from(index));
            assumptions = equal(assumptions, &pointer.offset_by_bytes(8 + index), &other);
        }
        for index in 0..elsewhere {
            let left = parameter_address(1_100_000 + u64::from(index));
            let right = parameter_address(1_200_000 + u64::from(index));
            assumptions = equal(assumptions, &left.offset_by_bytes(2), &right);
        }
        let (unwritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::read_meets_unwritten_storage_through_an_alias(
                state.memory(),
                state.memory(),
                &state.memory_point(),
                &pointer.offset_by_bytes(3),
                ProgramType::UInt8,
                &assumptions,
            )
        });
        assert!(unwritten, "{nearby} {elsewhere}");
        work
    };
    let small = work(0, 0);
    // The read asks for its pointer's class. The class roots found while the
    // pointer's own fact was stated are looked up again once any other
    // equality joins two classes: one step for each of two roots, however
    // many equalities follow.
    let beside_one = work(0, 1);
    assert!(beside_one <= small + 2, "{small} {beside_one}");
    for others in [2, 4, 16, 128, 1024] {
        assert_eq!(work(0, others), beside_one, "{others}");
    }
    let step = work(16, 0) - small;
    for doublings in [1, 3, 5] {
        let nearby = work(16 << doublings, 0) - small;
        assert!(nearby <= (step << doublings) + 16, "{nearby} {step}");
    }
}

fn dropped_bytes(size: u32) -> crate::kernel::primitives::DroppedBytes {
    crate::kernel::primitives::DroppedBytes { size, range: None }
}

/// Returning a borrowed range asks only about what calls dropped since entry,
/// not about the unwritten objects beside it.
#[test]
fn returning_a_borrowed_range_visits_only_what_was_dropped() {
    let work = |unwritten: u32, dropped: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let at = |start: u64, index: u32| parameter_address(start + u64::from(index));
        let owned = |at: Address| {
            let (first, end) = (KernelTerm::int32_literal(0), KernelTerm::int32_literal(1));
            MemoryRange::new_with_element_width(at, &first, &end, 4)
        };
        let range = owned(parameter_address(990_000));
        let mut memory = SymbolicMemory::new().with_uninitialized_object(range.start_pointer(), 4);
        let mut owners =
            ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range.clone()));
        for index in 0..unwritten {
            memory = memory.with_uninitialized_object(at(1_000_000, index), 4);
        }
        let entry = ExecutionState::new().with_memory(memory.clone());
        for index in 0..dropped {
            let object = at(1_100_000, index);
            memory = memory.with_dropped_object(object.clone(), 4, dropped_bytes(4));
            owners = owners.unchecked_with_fact(ResourceFact::own_memory(owned(object)));
        }
        let state = ExecutionState::new()
            .with_memory(memory)
            .with_resource_context(owners);
        let assumptions = PureFactContext::new();
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            borrowed_range_keeps_initialization(&entry, &state, &range, None, &[], &assumptions)
        });
        assert!(kept);
        work
    };
    let beside = [8, 32, 128, 512].map(|unwritten| work(unwritten, 4));
    assert!(
        beside.iter().all(|&work| work <= beside[0] * 2),
        "{beside:?}"
    );
    let dropped = [32, 64, 128].map(|dropped| work(8, dropped));
    assert!(dropped[1] > dropped[0], "{dropped:?}");
    assert!(
        dropped[2] - dropped[1] <= (dropped[1] - dropped[0]) * 3,
        "{dropped:?}"
    );
}

/// A lost prefix of unknown length is told from the rest it meets by their own
/// bounds, whatever other equalities the facts hold.
#[test]
fn a_lost_prefix_is_told_from_the_rest_whatever_else_is_known() {
    let work = |unrelated: u32, dropped: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = parameter_address(990_000);
        let split = crate::kernel::test_terms::uint64_var(Variable(980_000));
        let bound = crate::kernel::test_terms::uint64_literal;
        let prefix = MemoryRange::new_wide(pointer.clone(), &bound(0), &split, 1);
        let rest = MemoryRange::new_wide(pointer.clone(), &split, &bound(4), 1);
        let unbounded = SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN;
        let mut assumptions = PureFactContext::new();
        for index in 0..unrelated {
            let at = |start: u64| parameter_address(start + u64::from(index));
            assumptions = assumptions.assume_condition_field(
                StoredConditionTerm::address_equal(&at(1_000_000), &at(2_000_000)),
                true,
            );
        }
        let memory = SymbolicMemory::new().with_uninitialized_object(rest.start_pointer(), 4);
        let entry = ExecutionState::new().with_memory(memory.clone());
        let mut memory = memory;
        // The same prefix is dropped once, however often a call takes it.
        for _ in 0..dropped {
            let bytes = crate::kernel::primitives::DroppedBytes {
                size: unbounded,
                range: Some(prefix.clone()),
            };
            memory = memory.with_dropped_object(pointer.clone(), unbounded, bytes);
        }
        let state = ExecutionState::new().with_memory(memory);
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            borrowed_range_keeps_initialization(&entry, &state, &rest, None, &[], &assumptions)
        });
        assert!(kept);
        work
    };
    let known = [8, 32, 128, 512].map(|unrelated| work(unrelated, 1));
    assert!(known.iter().all(|&work| work <= known[0] * 2), "{known:?}");
    let again = [1, 8, 64].map(|dropped| work(8, dropped));
    assert!(again.iter().all(|&work| work == again[0]), "{again:?}");
}

/// Asking whether a lost object was written again steps once over each value
/// stored in it, whatever else is unwritten beside it.
#[test]
fn a_rewritten_loss_is_asked_about_once_per_value() {
    let work = |unwritten: u32, values: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let object = parameter_address(990_000);
        let mut memory = SymbolicMemory::new();
        for index in 0..unwritten {
            memory = memory
                .with_uninitialized_object(parameter_address(1_000_000 + u64::from(index)), 4);
        }
        let head = ExecutionState::new().with_memory(memory.clone());
        memory = memory.with_dropped_object(object.clone(), values * 4, dropped_bytes(values * 4));
        for index in 0..values {
            let value = ProgramValue::int32_literal(index);
            memory = memory.store(object.offset_by_bytes(index * 4), value);
        }
        let end = ExecutionState::new().with_memory(memory);
        let assumptions = PureFactContext::new();
        let (written, work) = crate::instrumentation::measure_deterministic_work(|| {
            dropped_memory_is_written_again(&head, &end, &assumptions)
                && without_drops_written_again(&head, &end, &assumptions).is_some()
        });
        assert!(written);
        work
    };
    let beside = [8, 32, 128, 512].map(|unwritten| work(unwritten, 4));
    assert!(
        beside.iter().all(|&work| work <= beside[0] * 2),
        "{beside:?}"
    );
    let values = [32, 64, 128, 256].map(|values| work(8, values));
    assert!(values[1] > values[0], "{values:?}");
    assert!(
        values[3] - values[2] <= (values[1] - values[0]) * 6,
        "{values:?}"
    );
}

/// Asking whether a copy refills what a call lost looks up its destination and
/// steps once over each value of its source, whatever else was lost beside it.
#[test]
fn a_copy_over_lost_bytes_visits_only_its_own_source() {
    let work = |lost: u32, values: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let (source, destination) = (parameter_address(990_000), parameter_address(990_001));
        let mut memory = SymbolicMemory::new();
        for index in 0..lost {
            let object = parameter_address(1_000_000 + u64::from(index));
            memory = memory.with_dropped_object(object, 4, dropped_bytes(4));
        }
        let size = values * 4;
        memory = memory.with_dropped_object(destination.clone(), size, dropped_bytes(size));
        for index in 0..values {
            let value = ProgramValue::int32_literal(index);
            memory = memory.store(source.offset_by_bytes(index * 4), value);
        }
        let state = ExecutionState::new().with_memory(memory);
        let assumptions = PureFactContext::new();
        let refills = |bytes: u32| {
            lost_object_a_copy_refills(
                state.memory(),
                &state.memory_point(),
                &destination,
                &source,
                Some(i64::from(bytes)),
                &assumptions,
            )
        };
        assert_eq!(refills(size - 1), None);
        let (lost, work) = crate::instrumentation::measure_deterministic_work(|| refills(size));
        assert_eq!(lost, Some((destination, size)));
        work
    };
    let beside = [8, 32, 128, 512].map(|lost| work(lost, 4));
    assert!(
        beside.iter().all(|&work| work <= beside[0] * 2),
        "{beside:?}"
    );
    let values = [32, 64, 128, 256].map(|values| work(8, values));
    assert!(values[1] > values[0], "{values:?}");
    assert!(
        values[3] - values[2] <= (values[1] - values[0]) * 6,
        "{values:?}"
    );
}

/// A loop's clause takes the claims the head makes of its bytes, from the
/// clauses beside it and no others.
#[test]
fn a_loop_clause_takes_its_claims_beside_any_number_of_others() {
    let literal = |value: i32| crate::kernel::test_terms::int32_literal(value as u32);
    let range = |base: u64, start: i32, end: i32| {
        MemoryRange::new(parameter_address(base), &literal(start), &literal(end))
    };
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let lent = range(980_000, 0, 4);
        let others = (1..=count).map(|index| {
            ResourceFact::own_memory(range(980_000 + index, 0, 4).claimed_written(true))
        });
        let head = ResourceContext::new()
            .unchecked_with_facts(others.chain([ResourceFact::own_memory(lent.clone())]))
            .with_claimed_written(&range(980_000, 1, 4).claimed_written(true));
        let body =
            ResourceContext::new().unchecked_with_facts([ResourceFact::own_memory(lent.clone())]);
        let ((body, every), work) = crate::instrumentation::measure_deterministic_work(|| {
            body.with_every_claim_of(&head, &lent, &assumptions)
        });
        assert!(every);
        let claims = |start, end| {
            let written = ResourceFact::view_memory(range(980_000, start, end));
            body.memory_ranges_beside(&lent).any(|held| {
                ResourceFact::own_memory(held.clone()).claims_written(&written, &assumptions)
            })
        };
        assert_eq!([claims(1, 4), claims(0, 1)], [true, false]);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] * 2 + 64),
        "{samples:?}"
    );
}

/// A loop exit drops the claims of the clauses beside a range it was lent.
/// Where many clauses share the base it looks at none it was not told of, and
/// says so.
#[test]
fn a_loop_exit_drops_claims_beside_any_number_of_others() {
    let literal = |value: i32| crate::kernel::test_terms::int32_literal(value as u32);
    let range = |base: u64, start: i32, end: i32| {
        MemoryRange::new(parameter_address(base), &literal(start), &literal(end))
    };
    for same_base in [false, true] {
        let mut samples = Vec::new();
        for count in [4, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let assumptions = PureFactContext::new();
            let own = |base, start, end| {
                ResourceFact::own_memory(range(base, start, end).claimed_written(true))
            };
            let others = (1..=count).map(|index| {
                let base = if same_base {
                    980_000
                } else {
                    980_000 + index as u64
                };
                own(base, 10 * index, 10 * index + 3)
            });
            let facts = others.chain([own(980_000, 0, 3)]);
            let mut frame = ResourceContext::new().unchecked_with_facts(facts);
            let lent = [range(980_000, 0, 3), range(980_000, 1, 2)];
            let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                lent.each_ref()
                    .map(|lent| frame.drop_claims_beside(lent, &assumptions))
            });
            let few = !same_base || count < 8;
            assert_eq!(found, [true, few], "same base {same_base}, {count}");
            let kept = frame.memory_ranges_beside(&lent[0]);
            assert!(
                kept.into_iter()
                    .all(|kept| { *kept != lent[0] || kept.claimed_windows().next().is_none() })
            );
            samples.push(work);
        }
        assert!(
            samples.iter().all(|&work| work <= samples[0] * 2 + 64),
            "same base {same_base}: {samples:?}"
        );
    }
}

/// The names equalities give bytes by an index are found from the pointer the
/// index counts from: equalities by an index from other pointers, and written
/// records under those, are not visited.
#[test]
fn forgetting_writes_named_by_an_index_visits_only_what_is_stated_from_its_pointer() {
    let pointer = parameter_address(990_000);
    let work = |related: u32, unrelated: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        let mut assumptions = PureFactContext::new();
        let mut state_name = |from: &Address, at: u64| {
            let name = parameter_address(at);
            assumptions = assumptions.clone().assume_condition_field(
                StoredConditionTerm::address_equal(
                    &name,
                    &from.offset_by_int32_elements(crate::kernel::test_terms::view(
                        &crate::kernel::test_terms::int32_var(Variable(at + 500_000)),
                    )),
                ),
                true,
            );
            memory = memory.clone().with_initialized_object(&name, 4);
        };
        for name in 0..related {
            state_name(&pointer, 1_000_000 + u64::from(name));
        }
        for name in 0..unrelated {
            let from = parameter_address(1_100_000 + u64::from(name));
            state_name(&from, 1_200_000 + u64::from(name));
        }
        let (changed, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.forget_written_records_by_index(
                &pointer.offset_by_bytes(16),
                8,
                |_, _| false,
                &assumptions,
            )
        });
        assert_eq!(changed, related != 0, "{related} {unrelated}");
        work
    };
    let small = work(1, 1);
    for unrelated in [8, 64, 512] {
        assert_eq!(work(1, unrelated), small, "{unrelated}");
    }
    let samples = [16, 32, 64, 128].map(|related| work(related, 1));
    for pair in samples.windows(2) {
        assert!(pair[1] <= 2 * pair[0], "{samples:?}");
    }
}

/// A clause taken by a `fold` is found under its own name, whatever other
/// pointers equal it: with no storage they could name, and beside a local.
#[test]
fn a_fold_of_a_held_clause_ignores_equal_pointers() {
    let literal = |value: i32| crate::kernel::test_terms::int32_literal(value as u32);
    for beside_a_local in [false, true] {
        let samples = [2u64, 16, 128].map(|aliases| {
            let _session = crate::kernel::VerificationSession::enter();
            let base = parameter_address(990_000);
            let element =
                MemoryRange::new(base.clone(), &literal(3), &literal(4)).claimed_written(true);
            let mut memory = SymbolicMemory::new();
            if beside_a_local {
                memory = memory.with_block("local:t", 4);
            }
            let state = ExecutionState::new()
                .with_resource_context(
                    ResourceContext::new()
                        .unchecked_with_facts([ResourceFact::own_memory(element.clone())]),
                )
                .with_memory(memory);
            let assumptions = (0..aliases).fold(PureFactContext::new(), |facts, index| {
                facts.assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &parameter_address(1_000_000 + index),
                        &base,
                    ),
                    true,
                )
            });
            let (written, work) = crate::instrumentation::measure_deterministic_work(|| {
                clause_can_be_folded_as_written(&state, &element, &[], &assumptions)
            });
            assert!(written);
            work
        });
        assert_eq!(samples[0], samples[1], "{samples:?}");
        assert_eq!(samples[1], samples[2], "{samples:?}");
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
                    &[],
                    None,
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

/// A pass that ends without some records the loop head has looks each one up
/// once, and reads the bodies of what the head holds folded once for all of
/// them. A pass that lost none reads no body.
#[test]
fn a_back_edge_reads_folded_bodies_once_for_the_records_a_pass_lost() {
    let definitions = [CompositeResourceDefinition::new(
        "cell",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![ResourceSpec::owned_memory(MemorySegment::new(
            crate::kernel::program_expression::variable("p"),
            crate::kernel::program_expression::int32_literal(0),
            crate::kernel::program_expression::int32_literal(1),
        ))],
        vec![],
    )];
    let work = |lost: u64, owners: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let object = |index| parameter_address(4_000_000 + index);
        let held = (0..owners).map(|index| {
            ResourceFact::own(Resource::Composite {
                name: "cell".into(),
                arguments: vec![crate::kernel::test_terms::int32_pointer(object(index)).into()]
                    .into(),
            })
        });
        let end = ExecutionState::new()
            .with_resource_context(ResourceContext::new().unchecked_with_facts(held));
        let mut memory = end.memory().clone();
        for index in 0..lost {
            memory = memory.with_initialized_object(&object(index), 4);
        }
        let head = end.clone().with_memory(memory);
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::call_initialization::loop_body_keeps_written_records(
                &head,
                &end,
                &definitions,
                &assumptions,
            )
        });
        assert_eq!(kept, lost <= owners);
        work
    };
    assert_eq!(work(0, 8), work(0, 512));
    for samples in [
        [8, 32, 128].map(|owners| work(1, owners)),
        [8, 32, 128].map(|both| work(both, both)),
    ] {
        for pair in samples.windows(2) {
            assert!(pair[1] > pair[0] && pair[1] <= pair[0] * 5, "{samples:?}");
        }
    }
    // One more lost record costs its own lookup, not another reading.
    let [one, many] = [1, 128].map(|lost| work(lost, 128));
    assert!(many <= one * 3, "{one} {many}");
}
