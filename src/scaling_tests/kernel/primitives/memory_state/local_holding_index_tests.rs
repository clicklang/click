// Scaling tests of `src/kernel/primitives/memory_state.rs` (module
// `aggregate_element_tests`): deterministic work measured at several input
// sizes. Included into its `scaling_tests` module; see "Scaling tests" in
// `docs/internals/testing.md`.

use super::*;

fn owner_cell(owner: u64, offset: i64) -> Address {
    Address::new(
        AddressBase::Concrete(format!("local:holding-owner-{owner}").into()),
        AddressOffset::constant(offset),
    )
}

// `size` aggregate locals of two int32 fields, each field holding its own
// variable.
fn owners(size: u64) -> (SymbolicMemory, ExecutionState) {
    let mut memory = SymbolicMemory::new();
    let mut state = ExecutionState::new();
    for owner in 0..size {
        memory = memory.with_block(format!("local:holding-owner-{owner}").as_str(), 8);
        for field in 0..2 {
            memory = memory.store(
                owner_cell(owner, 4 * field),
                int32(OldMachineTerm::var(Variable(9_320_000 + 2 * owner + field as u64))),
            );
        }
        state = state.with_aggregate_local(
            format!("owner{owner}"),
            super::holding_layout(),
            owner_cell(owner, 0),
        );
    }
    (memory, state)
}

// The index of local cells by held value is kept at each store: one store
// into a local aggregate's field costs the same however many other fields
// the memory already holds, up to the depth of the persistent maps (one unit
// per doubling at most). The upkeep is O(fields changed), not O(fields).
#[test]
fn a_local_store_keeps_the_holding_index_without_walking_other_cells() {
    let mut samples = Vec::new();
    for size in [4u64, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let (memory, _) = owners(size);
        let stored = int32(OldMachineTerm::var(Variable(9_329_999)));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.clone().store(owner_cell(size / 2, 4), stored.clone())
        });
        samples.push((size, work));
    }
    let (first_size, first_work) = samples[0];
    assert!(
        samples.iter().all(|(size, work)| {
            *work <= first_work + (size / first_size).ilog2() as usize
        }),
        "a local store walked the other cells: {samples:?}"
    );
}

// Naming a value held in a local aggregate's field reads that value's bucket:
// the work is the same, for a hit and for a miss, however many unrelated
// aggregate locals the state has.
#[test]
fn a_held_value_is_found_without_walking_unrelated_aggregate_locals() {
    let mut hits = Vec::new();
    let mut misses = Vec::new();
    for size in [4u64, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let (memory, state) = owners(size);
        let state = state.with_memory(memory);
        let target = Variable(9_320_000 + 2 * (size / 2) + 1);
        let (found, work) =
            crate::instrumentation::measure_deterministic_work(|| super::holder(&state, target));
        assert_eq!(found, Some((format!("owner{}", size / 2), "b".to_string(), 0)));
        hits.push((size, work));
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::holder(&state, Variable(9_329_998))
        });
        assert_eq!(found, None);
        misses.push((size, work));
    }
    for samples in [&hits, &misses] {
        assert!(
            samples.iter().all(|(_, work)| *work == samples[0].1),
            "naming a held value walked the aggregate locals: {samples:?}"
        );
    }
}
