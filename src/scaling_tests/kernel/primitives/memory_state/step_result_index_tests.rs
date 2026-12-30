// Scaling tests of `src/kernel/primitives/memory_state.rs` (module `step_result_index_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::int32_variable_value;

// Naming a value by the call that returned it reads the bucket of the
// value's key, so a statement with more unrelated call results adds no work.
#[test]
fn step_result_naming_work_does_not_grow_with_unrelated_results() {
    let _session = crate::kernel::VerificationSession::enter();
    let target = 7_100_000u64;
    let pointer = |id: u64| {
        Pointer::new(
            Address::new(
                AddressBase::Symbolic(Variable(id)),
                AddressOffset::constant(0),
            ),
            ProgramType::Void.ptr(),
        )
    };
    let target_pointer = pointer(7_100_001);
    let target_float = 7_100_002u64;
    let float = |id: u64| {
        crate::kernel::functions::symbolic_call_result(ProgramType::Float64, Variable(id))
    };
    let mut costs = Vec::new();
    for size in [4u32, 64, 1024] {
        let mut state = ExecutionState::new();
        for step in 0..size {
            state.set_step_result(step, int32_variable_value(7_200_000 + u64::from(step)));
            state.set_step_result(
                size + step,
                ProgramValue::Pointer(pointer(7_400_000 + u64::from(step))),
            );
        }
        for step in 0..size {
            state.set_step_result(3 * size + step, float(7_500_000 + u64::from(step)));
        }
        state.set_step_result(4 * size, float(target_float));
        state.set_step_result(2 * size, int32_variable_value(target));
        state.set_step_result(2 * size + 1, ProgramValue::Pointer(target_pointer.clone()));
        let results = state.step_results.clone().expect("results were set");
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                results
                    .keyed_by_variable(Variable(target))
                    .map(|(step, _)| step)
                    .collect::<Vec<_>>(),
                results
                    .keyed_by_address(target_pointer.address())
                    .map(|(step, _)| step)
                    .collect::<Vec<_>>(),
                results
                    .keyed_by_float_variable(KernelFloatType::Float64, Variable(target_float))
                    .map(|(step, _)| step)
                    .collect::<Vec<_>>(),
            )
        });
        assert_eq!(found, (vec![2 * size], vec![2 * size + 1], vec![4 * size]));
        costs.push((size, work));
    }
    assert!(
        costs.iter().all(|(_, work)| *work == costs[0].1),
        "step-result naming work must not grow with unrelated results: {costs:?}"
    );
}

// Ending a result drops it from its bucket: a later lookup does not find it.
#[test]
fn an_ended_step_result_leaves_its_bucket() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut state = ExecutionState::new();
    state.set_step_result(3, int32_variable_value(7_300_000));
    state.end_step_results(&[3]);
    assert!(state.step_results.is_none());
    state.set_step_result(4, int32_variable_value(7_300_001));
    state.set_step_result(4, int32_variable_value(7_300_002));
    let results = state.step_results.clone().expect("results were set");
    assert_eq!(results.keyed_by_variable(Variable(7_300_001)).count(), 0);
    assert_eq!(
        results
            .keyed_by_variable(Variable(7_300_002))
            .map(|(step, _)| step)
            .collect::<Vec<_>>(),
        vec![4]
    );
}
