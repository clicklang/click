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
