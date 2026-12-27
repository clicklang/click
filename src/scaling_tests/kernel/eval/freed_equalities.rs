use super::*;

fn place(base: AddressBase) -> Address {
    Address::new(base, AddressOffset::constant(0))
}

fn named(id: u64) -> Address {
    place(AddressBase::Symbolic(Variable(id)))
}

fn equal(left: &Address, right: &Address) -> Proposition {
    Proposition::condition_is(StoredConditionTerm::address_equal(left, right), true)
}

/// `count` pairs of equal pointers that have nothing to do with a freed block.
fn unrelated_equalities(count: u64) -> PureFactContext {
    (0..count).fold(PureFactContext::new(), |facts, index| {
        let pointer = 10_000 + 2 * index;
        facts.assume_proposition(equal(&named(pointer), &named(pointer + 1)))
    })
}

/// A state holding block 0, with `count` other blocks already freed.
fn state_after_frees(count: u64) -> ExecutionState {
    let facts = PureFactContext::new();
    let claim = |memory: SymbolicMemory, block: u64| {
        memory
            .with_heap_allocation_claim(place(AddressBase::Heap(block)), AllocationSize::int32(4))
            .unwrap()
    };
    let memory = (1..=count).fold(claim(SymbolicMemory::new(), 0), |memory, block| {
        claim(memory, block)
            .free_heap_block(&place(AddressBase::Heap(block)), &facts)
            .unwrap()
    });
    ExecutionState::new().with_memory(memory)
}

fn free_first(state: &ExecutionState) -> ExecutionState {
    let memory = state
        .memory()
        .clone()
        .free_heap_block(&place(AddressBase::Heap(0)), &PureFactContext::new())
        .unwrap();
    state.clone().with_memory(memory)
}

/// A free visits the pointers equal to its block, not the other equalities
/// held or the blocks freed before.
#[test]
fn marking_a_freed_blocks_pointers_visits_only_those_equal_to_it() {
    let work_with = |unrelated: u64, related: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let freed = place(AddressBase::Heap(0));
        let facts = (0..related).fold(unrelated_equalities(unrelated), |facts, index| {
            facts.assume_proposition(equal(&named(100 + index), &freed))
        });
        let before = state_after_frees(unrelated);
        // The step before this one filed the blocks freed until then.
        before.memory().retain_freed_allocations(&facts);
        let mut after = free_first(&before);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            mark_pointers_equal_to_freed_since(&before, &mut after, &facts);
        });
        assert_eq!(after.maybe_freed.len() as u64, related);
        work
    };
    let unrelated = [16, 64, 256].map(|size| work_with(size, 1));
    assert!(
        unrelated.windows(2).all(|pair| pair[1] <= pair[0] + 48),
        "{unrelated:?}"
    );
    let related = [8, 32, 128].map(|size| work_with(1, size));
    assert!(
        related.windows(2).all(|pair| pair[1] <= 6 * pair[0]),
        "{related:?}"
    );
}

/// A join visits the equalities an arm learned, not those held at the branch.
#[test]
fn marking_what_an_arm_learned_visits_only_its_own_equalities() {
    let work = [16u64, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let split = unrelated_equalities(size);
        let arm = split
            .clone()
            .assume_proposition(equal(&named(100), &place(AddressBase::Heap(0))));
        let mut state = free_first(&state_after_frees(size));
        state.memory().retain_freed_allocations(&arm);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            state.mark_equalities_learned_since(&split, &arm);
        });
        assert!(state.maybe_freed.contains_key(&named(100).base));
        assert!(state.maybe_freed.len() <= 2);
        work
    });
    assert!(
        work.windows(2).all(|pair| pair[1] <= pair[0] + 48),
        "{work:?}"
    );
}

/// Nor does a join visit the comparisons made before the branch.
#[test]
fn marking_what_an_arm_compared_visits_only_its_own_comparisons() {
    let compared = |left: &Address, right: &Address| {
        Proposition::condition_is(
            StoredConditionTerm::numeric_pointer_address_equal(left, right),
            true,
        )
    };
    let freed = place(AddressBase::Heap(0));
    let work = [16u64, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        // Half of the earlier comparisons are with the freed pointer itself.
        let split = (0..size).fold(PureFactContext::new(), |facts, index| {
            let pointer = 10_000 + 2 * index;
            facts
                .assume_proposition(compared(&named(pointer), &named(pointer + 1)))
                .assume_proposition(compared(&named(20_000 + index), &freed))
        });
        let arm = split
            .clone()
            .assume_proposition(compared(&named(100), &freed));
        let mut state = free_first(&state_after_frees(size));
        state.memory().retain_freed_allocations(&arm);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            state.mark_equalities_learned_since(&split, &arm);
        });
        assert!(state.maybe_freed.contains_key(&named(100).base));
        assert!(state.maybe_freed.len() <= 2);
        work
    });
    assert!(
        work.windows(2).all(|pair| pair[1] <= pair[0] + 48),
        "{work:?}"
    );
}

/// A cell that one arm of each branch in a row may set is asked about at each
/// join once, whether it is used after every join or after the last.
#[test]
fn asking_what_joined_arms_left_in_a_cell_visits_each_join_once() {
    let measure = |joins: u64, use_each: bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let cell = place("local:cell".into());
        let memory = free_first(&state_after_frees(1)).memory().clone();
        let start = ExecutionState::new().with_memory(memory.with_block(cell.base.clone(), 8));
        let mut current = start;
        current.once_stale_cells.insert(cell.clone(), ());
        let ask = |state: &ExecutionState| {
            let read = state
                .program_point()
                .symbolic_pointer_version_load(&cell, ProgramType::Void.ptr());
            let address = read.pointer().unwrap().address().clone();
            assert!(address.as_loaded_value().is_some());
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(joined_stale_mark(state, &address, &facts).is_none());
            })
            .1
        };
        let mut most = 0;
        for join in 0..joins {
            let kept = current.clone();
            let set = current.clone().with_memory(
                current
                    .memory()
                    .clone()
                    .store(cell.clone(), ProgramValue::pointer(named(100 + join))),
            );
            let mut joined = current.clone();
            joined.join_program_points(&kept, &set, current.path_link());
            joined.note_joined_arms(&current, [&kept, &set], [&facts, &facts]);
            assert_eq!(joined.joined_since.len() as u64, join + 1);
            if use_each {
                most = most.max(ask(&joined));
            }
            current = joined;
        }
        let first = ask(&current);
        (most, first, ask(&current))
    };
    let each = [8u64, 32, 128].map(|joins| measure(joins, true));
    assert!(
        each.iter().all(|&(most, ..)| most <= each[0].0 + 16),
        "{each:?}"
    );
    let last = [8u64, 32, 128].map(|joins| measure(joins, false));
    assert!(
        last.windows(2).all(|pair| pair[1].1 <= 6 * pair[0].1),
        "{last:?}"
    );
    assert!(
        last.iter().all(|&(_, _, again)| again <= last[0].2 + 16),
        "{last:?}"
    );
}

/// Writes that may reach every cell make each join a possible change of each.
/// The joins are asked only about cells that held a stale pointer.
#[test]
fn reading_many_cells_after_many_joins_asks_no_join_about_a_cell_never_stale() {
    let measure = |size: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let cells = (0..size)
            .map(|index| {
                Address::new(
                    AddressBase::Symbolic(Variable(500)),
                    AddressOffset::constant(8 * index as i64),
                )
            })
            .collect::<Vec<_>>();
        let memory = free_first(&state_after_frees(1)).memory().clone();
        let mut current = ExecutionState::new().with_memory(memory);
        let ((), joining) = crate::instrumentation::measure_deterministic_work(|| {
            for join in 0..size {
                let kept = current.clone();
                let value = ProgramValue::pointer(named(1000 + join));
                let memory = current.memory().clone().store(named(3000 + join), value);
                let set = current.clone().with_memory(memory);
                let mut joined = current.clone();
                joined.join_program_points(&kept, &set, current.path_link());
                joined.note_joined_arms(&current, [&kept, &set], [&facts, &facts]);
                current = joined;
            }
        });
        let ((), reading) = crate::instrumentation::measure_deterministic_work(|| {
            for cell in &cells {
                let read = current
                    .program_point()
                    .symbolic_pointer_version_load(cell, ProgramType::Void.ptr());
                let address = read.pointer().unwrap().address().clone();
                assert!(joined_stale_mark(&current, &address, &facts).is_none());
            }
        });
        (joining, reading)
    };
    let work = [8u64, 32, 128].map(|size| measure(size));
    assert!(
        work.windows(2)
            .all(|pair| pair[1].0 <= 6 * pair[0].0 && pair[1].1 <= 6 * pair[0].1),
        "{work:?}"
    );
}
