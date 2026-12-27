// Scaling tests of `src/kernel/tests/thread_transition_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as roots;
use crate::kernel::{CompareRelation, MachineIntegerType};

#[test]
fn pending_status_resolution_scales_with_explicit_intervening_work() {
    let status = roots::int32_var(Variable(890_000));
    let zero = crate::kernel::StoredConditionTerm::written_machine_comparison(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [
            crate::kernel::MachineOperandView::Shared(&status),
            crate::kernel::MachineOperandView::Shared(&roots::int32_literal(0)),
        ],
    );
    let success_assumptions =
        PureFactContext::new().assume_proposition(Proposition::condition_is(zero.clone(), true));
    let failure_assumptions =
        PureFactContext::new().assume_proposition(Proposition::condition_is(zero, false));
    let base = parent(1);
    let mut samples = Vec::new();
    for size in [8usize, 16, 32, 64] {
        let mut pending = PendingThreadCreate::new(
            roots::stored(status.clone()),
            Address::null(),
            ThreadHandle(890_001).machine_root(),
            &base,
            &base,
            None,
        );
        let mut visible = base.clone();
        for index in 0..size {
            let value = int32(index as u32);
            visible.set_memory(visible.memory().clone().store(pointer(0), value.clone()));
            pending = pending.with_delta(crate::kernel::threads::PendingThreadMemoryDelta::Store {
                pointer: pointer(0),
                value,
            });
        }
        let failed = pending.resolve(&visible, &failure_assumptions).unwrap();
        assert_eq!(failed.memory(), visible.memory());
        let (resolved, work) = crate::instrumentation::measure_deterministic_work(|| {
            pending.resolve(&visible, &success_assumptions).unwrap()
        });
        assert_eq!(
            resolved.memory().load(&pointer(0)),
            ExpressionOutcome::Value(int32((size - 1) as u32))
        );
        assert!(work >= size);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 3,
            "pending resolution grew faster than explicit work: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2s in the parallel gate"]
fn thread_recovery_work_depends_on_one_child_not_the_outstanding_registry() {
    let (worker, termination) = worker();
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [8, 16, 32, 64] {
        let mut context = ThreadContext::new(parent(size)).unwrap();
        let mut budget = ExecutionBudget::new();
        let mut handles = Vec::new();
        for index in 0..size {
            let (next, handle) = spawn(&context, index, &worker, &termination, &mut budget);
            context = next;
            handles.push(handle);
        }
        let ((next, _), work) = crate::instrumentation::measure_deterministic_work(|| {
            context
                .join(
                    handles[0],
                    JoinRuntimeAssumption::ValidJoinSucceeds,
                    &assumptions,
                )
                .unwrap()
        });
        assert!(work > 0);
        samples.push((size, work));
        // The last child's borrow must survive even the oldest child's join.
        assert!(
            next.parent()
                .borrow_ledger()
                .unwrap()
                .memory_access_refusal(
                    &range(size - 1, 1, 2),
                    &assumptions,
                    crate::kernel::BorrowRefusalOperation::MemoryAccess,
                )
                .is_some()
        );
    }
    assert!(
        samples.last().unwrap().1 <= samples[0].1 * 2,
        "joining one child must not scan the ambient ledger/frame: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn joining_one_of_many_shared_readers_touches_only_its_share_branch() {
    let function = thread_reader_function();
    let (reader, termination) = certify_worker(function.clone());
    let view = ResourceFact::view_memory(range(0, 0, 1));
    let state = execution_state_with_borrowed_contract_inputs(
        parent(1).with_resource_context(ResourceContext::new().unchecked_with_fact(view.clone())),
        &function,
        &[crate::kernel::program_expression::pointer_value(pointer(0))],
        &PureFactContext::new(),
    )
    .unwrap();
    let occurrence = state.resources().occurrences_for_fact(&view)[0];
    let root_binding = state.borrow_bindings().get(&occurrence).unwrap().clone();
    let mut samples = Vec::new();
    for size in [8, 16, 32, 64] {
        let mut context = ThreadContext::new(state.clone()).unwrap();
        let mut handles = Vec::new();
        let mut budget = ExecutionBudget::new();
        for _ in 0..size {
            let (next, handle) = spawn(&context, 0, &reader, &termination, &mut budget);
            context = next;
            handles.push(handle);
        }
        let ((next, _), work) = crate::instrumentation::measure_deterministic_work(|| {
            context
                .join(
                    handles[0],
                    JoinRuntimeAssumption::ValidJoinSucceeds,
                    &PureFactContext::new(),
                )
                .unwrap()
        });
        samples.push((size, work));
        context = next;
        for handle in handles.into_iter().skip(1) {
            context = context
                .join(
                    handle,
                    JoinRuntimeAssumption::ValidJoinSucceeds,
                    &PureFactContext::new(),
                )
                .unwrap()
                .0;
        }
        assert_eq!(
            context.parent().borrow_bindings().get(&occurrence),
            Some(&root_binding)
        );
    }
    assert!(
        samples.last().unwrap().1 <= samples[0].1 * 3,
        "joining a fixed shared reader scanned unrelated children: {samples:?}"
    );
}

#[test]
fn joining_one_worker_keeps_the_current_frame_as_owners_and_aliases_grow() {
    for aliases in [false, true] {
        let mut samples = Vec::new();
        for size in [4_usize, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let (worker, termination) = worker();
            let mut assumptions = PureFactContext::new();
            if aliases {
                for index in 0..size {
                    assumptions = assumptions.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &pointer(0),
                            &Address::symbolic(Variable(8_796_000 + index as u64)),
                        ),
                        true,
                    );
                }
            }
            let state = parent_in(
                ResourceContext::new_with_equalities(&assumptions),
                if aliases { 1 } else { size + 1 },
            );
            let context = ThreadContext::new(state).unwrap();
            let (context, handle) = context
                .spawn(
                    &worker,
                    Some(&termination),
                    ProgramValue::pointer(pointer(0)),
                    &assumptions,
                    &ExecutionEnvironment::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap()
                .unwrap();
            let ((joined, _), work) = crate::instrumentation::measure_deterministic_work(|| {
                context
                    .join(
                        handle,
                        JoinRuntimeAssumption::ValidJoinSucceeds,
                        &assumptions,
                    )
                    .unwrap()
            });
            assert!(
                joined
                    .parent()
                    .resources()
                    .satisfies_fact(&ResourceFact::own_memory(range(0, 0, 1)), &assumptions)
            );
            assert!(
                joined
                    .join(
                        handle,
                        JoinRuntimeAssumption::ValidJoinSucceeds,
                        &assumptions
                    )
                    .is_err()
            );
            samples.push(work);
        }
        eprintln!("worker join aliases={aliases}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "{aliases}: {samples:?}"
        );
    }
}

#[test]
fn a_worker_with_no_inputs_shares_the_frame_and_the_declarations() {
    use crate::kernel::CompositeResourceDefinition;
    use std::sync::Arc;
    let samples = [1usize, 16, 256].map(|size| {
        let definitions = (0..size)
            .map(|index| {
                CompositeResourceDefinition::new(
                    format!("unrelated{index}"),
                    vec![],
                    None,
                    false,
                    vec![],
                    vec![],
                )
            })
            .collect();
        let function = program_function(
            ProgramType::Int32,
            "empty_job",
            vec![program_parameter("p", ProgramType::Int32.ptr())],
            program_return(crate::kernel::program_expression::int32_literal(0)),
        )
        .with_contract(
            vec![],
            vec![],
            vec![],
            vec![FunctionContractClaim::body_safety()],
            true,
        )
        .with_composite_resource_definitions(definitions);
        let (worker, termination) = certify_worker(function);
        let caller = ThreadContext::new(parent(size)).unwrap();
        let definitions = &worker
            .function
            .contract_interface()
            .composite_resource_definitions;
        let mut budget = ExecutionBudget::new();
        let mut run = |parent: &ThreadContext| {
            let references = Arc::strong_count(definitions);
            crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    let (running, handle) = spawn(parent, 0, &worker, &termination, &mut budget);
                    // The pending call retains the shared vocabulary for returning
                    // outputs. Copying every definition would leave this count flat.
                    assert!(Arc::strong_count(definitions) > references);
                    running
                        .join(
                            handle,
                            JoinRuntimeAssumption::ValidJoinSucceeds,
                            &PureFactContext::new(),
                        )
                        .unwrap()
                        .0
                })
            })
        };
        // Exercise the actual returned frame before repeating on the original
        // input. Both must retain the variable ceilings of untouched subtrees.
        let ((first, cold), cold_indexed) = run(&caller);
        let ((joined, returned), returned_indexed) = run(&first);
        let ((_, work), indexed) = run(&caller);
        assert_eq!(joined.parent().resources(), caller.parent().resources());

        // Inserting and removing the completion can rebalance the ownership
        // indexes. Compare first-use costs on the same tree so cheaper paths
        // after a join cannot be mistaken for extra visits on the first call.
        assert!(
            cold <= work + size + 16 && cold_indexed <= indexed + size + 16,
            "initial reservation exceeded one visit per input fact at {size}: \
             cold ({cold}, {cold_indexed}), warm ({work}, {indexed})"
        );
        assert!(
            returned <= work + 8 && returned_indexed <= indexed + 16,
            "join lost the indexed frame at {size}: \
             returned ({returned}, {returned_indexed}), warm ({work}, {indexed})"
        );
        [(work, indexed), (returned, returned_indexed)]
    });
    for frame in [0, 1] {
        for sample in &samples {
            assert!(
                sample[frame].0 <= samples[0][frame].0 + 8,
                "empty invocation visited unrelated resources: {samples:?}"
            );
        }
        // The private argument view and completion update several AVL
        // indexes. Sixteen times as many owners may never double the work.
        for pair in samples.windows(2) {
            assert!(
                pair[1][frame].1 < 2 * pair[0][frame].1,
                "frame indexing: {samples:?}"
            );
        }
    }
}

#[test]
fn joining_a_named_invocation_ignores_other_calls_of_the_same_worker() {
    check_named_join([1, 4, 16]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.35s in CI preparing 256 concurrent readers of one cell"]
fn joining_a_named_invocation_among_256_other_readers() {
    check_named_join([1, 16, 256]);
}

fn check_named_join(sizes: [usize; 3]) {
    // Every invocation has the same worker, argument and footprint. Only
    // the returned handle and the success binder can distinguish them.
    let (worker, termination) = certify_worker(thread_reader_function());
    let assumptions = PureFactContext::new();
    let environment = ExecutionEnvironment::new();
    let mut ids = crate::kernel::ResourceBinderIds::default();
    let mut samples = Vec::new();
    for size in sizes {
        let mut budget = ExecutionBudget::new();
        let owned = ResourceFact::own_memory(range(0, 0, 1));
        let state =
            parent(1).with_resource_context(ResourceContext::new().unchecked_with_fact(owned));
        let mut context = ThreadContext::new(state).unwrap();
        let mut children = Vec::new();
        for _ in 0..=size {
            let mut pending = context
                .prepare_create(
                    &worker,
                    Some(&termination),
                    ProgramValue::pointer(pointer(0)),
                    &assumptions,
                    &environment,
                    &mut budget,
                )
                .unwrap()
                .unwrap();
            assert!(pending.take_obligations().is_empty());
            let name = ids.authority();
            let (next, handle) = pending.success_as(Some(name)).unwrap();
            children.push((handle, name));
            context = next;
        }
        let (handle, name) = children[0];
        let absent = ids.authority();
        let runtime = JoinRuntimeAssumption::ValidJoinSucceeds;
        let ((recovery, work), indexed) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for wrong in [absent, children[size].1] {
                    assert!(
                        context
                            .join_selected(handle, Some(wrong), runtime, &assumptions)
                            .is_err()
                    );
                }
                // A preserving helper only selects the right. A successful
                // join also returns the loan through both interval indexes.
                assert_eq!(
                    context.parent().resolve_named_authority(name),
                    Some(&handle.completion_fact())
                );
                let ((next, _), recovery) = crate::persistent::measure_persistent_work(|| {
                    context
                        .join_selected(handle, Some(name), runtime, &assumptions)
                        .unwrap()
                });
                assert!(
                    next.join_selected(handle, Some(name), runtime, &assumptions)
                        .is_err()
                );
                assert!(next.parent().resolve_named_authority(name).is_none());
                assert!(
                    next.parent()
                        .resolve_named_authority(children[size].1)
                        .is_some()
                );
                recovery
            })
        });
        samples.push((size, work, indexed - recovery, recovery));
    }
    for &(size, work, selection, _) in &samples {
        let height = size.ilog2() as usize;
        assert!(
            work == samples[0].1 && selection <= samples[0].2 + 12 * height,
            "one join visited unrelated children: {samples:?}"
        );
    }
    // Removing the same loan updates a fixed number of interval ancestors.
    // Only the height of the share and holder indexes can grow.
    for pair in samples.windows(2) {
        assert!(pair[1].3 < 2 * pair[0].3, "loan recovery: {samples:?}");
    }
}
