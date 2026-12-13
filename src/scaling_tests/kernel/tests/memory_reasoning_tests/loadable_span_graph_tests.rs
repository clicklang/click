// Scaling tests of `src/kernel/tests/memory_reasoning_tests.rs` (module `loadable_span_graph_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn direct_loadable_span_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let memory = SymbolicMemory::new();
        let base = Address::symbolic(Variable(9_320_010));
        let range_bytes = span(var(0));
        let fact = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: memory.clone(),
            base: base.clone(),
            bytes: crate::kernel::StoredMachineTerm::from_written_word(
                crate::kernel::MachineIntegerType::Int32,
                (range_bytes.clone()),
            ),
            wide: false,
        };
        let mut context = PureFactContext::new().assume_proposition(fact);
        for index in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::int32_equal(var(index), var(index + 1)),
                true,
            );
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                let goal_bytes = span(var(index));
                assert!(context.proves_memory_loadable_for_memory_resolution(
                    &memory,
                    &Default::default(),
                    &base,
                    &crate::kernel::StoredMachineTerm::from_written_word(
                        crate::kernel::MachineIntegerType::Int32,
                        goal_bytes.clone()
                    ),
                ));
                assert!(context.proves_loadable_region_from_range(
                    &base,
                    (&range_bytes).into(),
                    &base,
                    (&goal_bytes).into(),
                ));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 300 * size as usize, "size={size}, work={work}");
    }
}

/// Catches a loadability, loadability-shape, or separation index that copies
/// itself or is rebuilt when a forked context files one more fact: the block
/// indexes are persistent, so the fork shares every other block's facts with
/// its parent instead of copying an index that grows with the path.
#[test]
fn filing_a_loadable_fact_in_a_fork_shares_every_other_block() {
    let memory = SymbolicMemory::new();
    let loadable = |id: u64| Proposition::MemoryLoadable {
        point: Default::default(),
        memory: memory.clone(),
        base: Address::symbolic(Variable(9_330_000 + id)),
        bytes: crate::kernel::StoredMachineTerm::from_written_word(
            crate::kernel::MachineIntegerType::Int32,
            (span(var(id))),
        ),
        wide: false,
    };
    let mut parent = PureFactContext::new();
    for id in 0..64 {
        parent = parent.assume_proposition(loadable(id));
    }
    let fork = parent.clone().assume_proposition(loadable(1_000));
    for id in 0..64 {
        let block = Address::symbolic(Variable(9_330_000 + id)).base.clone();
        let (Some(before), Some(after)) = (
            parent.memory_loadable_facts.get(&block),
            fork.memory_loadable_facts.get(&block),
        ) else {
            panic!("block {id} keeps its loadability fact");
        };
        assert!(
            before.shares_root_with(after),
            "the fork copied the facts of an untouched block {id}"
        );
        let (Some(before), Some(after)) = (
            parent.memory_loadable_shape_facts.get(&block),
            fork.memory_loadable_shape_facts.get(&block),
        ) else {
            panic!("block {id} keeps its loadability shape");
        };
        assert!(
            before.shares_root_with(after),
            "the fork rebuilt the shape index of an untouched block {id}"
        );
    }
    let new_base = Address::symbolic(Variable(9_330_000 + 1_000));
    assert_eq!(
        fork.memory_loadable_exact_candidates_for_base(&new_base)
            .cloned()
            .collect::<Vec<_>>(),
        vec![loadable(1_000)]
    );
}

/// Catches a memory-load condition index that is rebuilt over every
/// condition fact after an insertion: the index is persistent and updated
/// per fact, so a fork that files one more load condition still shares
/// every other load's bucket with its parent.
#[test]
fn filing_a_load_condition_in_a_fork_shares_every_other_load() {
    let pointer = |id: u64| {
        Address::new(
            format!("load-condition-index-{id}").into(),
            AddressOffset::constant(0),
        )
    };
    let load_condition = |id: u64| {
        crate::kernel::KernelFloatType::Float64.comparison(
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory(SymbolicMemory::new()))),
                Box::new(pointer(id)),
                crate::kernel::LoadKind::Float64,
            ),
            var(id),
            crate::kernel::ComparisonOperator::Equal,
        )
    };
    let key = |id: u64| {
        let pointer = pointer(id);
        (
            pointer.base.clone(),
            crate::kernel::assumptions::memory_blind_pointer_fingerprint(&pointer),
        )
    };
    let mut parent = PureFactContext::new();
    for id in 0..64 {
        parent = parent.assume_condition_field(load_condition(id), true);
    }
    let admitted = load_condition(1_000);
    let fork = parent
        .clone()
        .assume_proposition(Proposition::condition_is(admitted.clone(), true));
    for id in 0..64 {
        let (Some(before), Some(after)) = (
            parent.memory_load_condition_facts.get(&key(id)),
            fork.memory_load_condition_facts.get(&key(id)),
        ) else {
            panic!("load {id} keeps its condition");
        };
        assert!(
            before.shares_root_with(after),
            "the fork rebuilt the bucket of an untouched load {id}"
        );
    }
    let mut rebuilt = fork.clone();
    rebuilt.rebuild_memory_load_condition_facts();
    for context in [&fork, &rebuilt] {
        let candidates = context
            .exact_memory_load_condition_candidates(&pointer(1_000))
            .collect::<Vec<_>>();
        let [(candidate, true)] = candidates.as_slice() else {
            panic!("expected the admitted load premise")
        };
        assert!(std::ptr::eq(
            candidate.root().unwrap().node(),
            admitted.root().unwrap().node()
        ));
    }
    assert!(
        parent
            .exact_memory_load_condition_candidates(&pointer(1_000))
            .next()
            .is_none()
    );
}

/// Selected scalar versions already have their historical identity. Adding
/// more facts about one address must not add load-time history searches.
#[test]
fn integer_read_facts_do_not_grow_load_time_transport_work() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let pointer = Address::symbolic(Variable(9_330_000));
    let read = OldMachineTerm::read_named(
        ProgramPoint::at(&memory),
        Box::new(pointer.clone()),
        crate::kernel::LoadKind::Int32,
    );
    for count in [16, 32, 64] {
        let mut facts = PureFactContext::new();
        for i in 0..count {
            facts = facts.assume_condition_field(
                StoredConditionTerm::int32_equal(read.clone(), var(9_331_000 + i)),
                true,
            );
        }
        let (candidates, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts
                .exact_memory_load_condition_candidates(&pointer)
                .count()
        });
        assert_eq!(candidates, 0);
        assert!(work <= 1);
        assert_eq!(
            facts.decide_boolean_operand(
                StoredConditionTerm::int32_equal(read.clone(), var(9_331_000)).producer_view()
            ),
            Some(true)
        );
    }
}
