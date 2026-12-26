// Scaling tests of `src/kernel/proof/execution.rs` (module `borrow_scaling_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn interface_binding_inheritance_visits_only_claimed_bindings() {
    for count in [16, 64, 256] {
        for claimed in [0, 1, count] {
            let (arm, successor) = interface_join_states(count, claimed);
            let empty = ExecutionState::new();
            let (inherited, work) = crate::instrumentation::measure_deterministic_work(|| {
                interface_successor_borrows_are_inherited(&successor, [&empty, &arm])
            });
            assert!(inherited);
            assert_eq!(work, 2 * claimed, "{count} held, {claimed} claimed");

            // A miss also costs only a lookup in each arm, even when the
            // missing binding describes a resource at a fresh occurrence.
            let (other, _) = interface_join_states(count, 0);
            let (inherited, work) = crate::instrumentation::measure_deterministic_work(|| {
                interface_successor_borrows_are_inherited(&successor, [&other, &other])
            });
            assert_eq!(inherited, claimed == 0);
            assert_eq!(work, if claimed == 0 { 0 } else { 2 });
        }
    }
}

#[test]
fn loop_head_havoc_work_over_cells_and_symbolic_borrows() {
    let mut samples = Vec::new();
    for count in [8, 16, 32, 64] {
        let ledger = symbolic_contract_input_ledger(count);
        let memory = cells_in_the_symbolic_block(count);
        let (havoced, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.with_loop_memory_havoc_preserving_borrows(
                Variable(7),
                &BTreeSet::new(),
                None,
                Some(&ledger),
            )
        });
        // None of the symbolic borrows protects these concrete addresses.
        // Before the removal, every cell searched the whole borrow bucket.
        for index in 0..count {
            assert!(
                !havoced.has_known_cell_at(&Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::constant(4 * index as i64)
                )),
                "a cell no borrow protects must not survive the havoc"
            );
        }
        samples.push((count, work));
    }
    // Before: 86, 287, 1071, 4175. Indexed retention: 30, 47, 79, 143.
    assert_near_linear("loop-head havoc cells and symbolic borrows", &samples);
    for (count, work) in &samples {
        assert!(
            *work <= 4 * count + 16,
            "loop-head havoc must not query every symbolic borrow per cell: {samples:?}"
        );
    }
}

#[test]
fn loop_head_havoc_symbolic_read_ignores_other_borrows() {
    let mut samples = Vec::new();
    for count in [8, 16, 32, 64] {
        let ledger = symbolic_contract_input_ledger(count);
        let pointer = parameter_view(0).memory_range().unwrap().base().clone();
        let memory = SymbolicMemory::new().store(pointer.clone(), int32(7));
        let (havoced, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.with_loop_memory_havoc_preserving_borrows(
                Variable(7),
                &BTreeSet::new(),
                None,
                Some(&ledger),
            )
        });
        assert!(havoced.has_known_cell_at(&pointer));
        samples.push((count, work));
    }
    assert!(samples[0].1 > 0);
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 8),
        "one symbolic read must select its origin, not search other borrows: {samples:?}"
    );
}

#[test]
fn a_join_under_a_view_after_a_call_on_one_arm_ignores_unrelated_storage() {
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let mut memory = cells_in_the_symbolic_block(count);
        for index in 0..count {
            memory = memory.with_block(format!("global:unrelated_{index}"), 4);
        }
        let idle = ExecutionState::new()
            .with_memory(memory.clone())
            .with_borrow_ledger(Some(symbolic_contract_input_ledger(count)));
        let written = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let called = idle.clone().with_memory(memory.with_call_memory_havoc(
            Variable(7),
            &[crate::kernel::test_terms::int32_width_range(
                written, 0, 1, 4,
            )],
            &PureFactContext::new(),
            None,
        ));
        let siblings = [&called, &idle];
        let (joined, work) = crate::instrumentation::measure_deterministic_work(|| {
            siblings.map(|arm| {
                crate::kernel::abstract_execution_state_for_interface_join_across(arm, &siblings, 0)
                    .expect("a call's history markers are not storage")
            })
        });
        assert_eq!(joined[0], joined[1]);
        samples.push((count, work));
    }
    assert!(samples[0].1 > 0);
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 * 3),
        "the join must visit only what the call changed: {samples:?}"
    );
}
