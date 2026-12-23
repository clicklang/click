// Scaling tests of `src/kernel/eval/statements.rs`: deterministic work measured at several
// input sizes. Included as a module of that file; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// The work of `writes` stores through a pointer that nothing names, in a frame
/// of `private` locals whose address is never taken and `taken` ones whose is.
/// With `held_back`, the writer was given none of the latter's cells and they
/// keep their values; otherwise every one must lose the value it had.
fn unnamed_pointer_write_work(private: u32, taken: u32, writes: u32, held_back: bool) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    crate::kernel::set_never_address_taken_locals(
        (0..private)
            .map(|index| format!("private_{index}").into())
            .collect(),
    );
    let value = crate::kernel::test_terms::int32_literal_value;
    let mut state = ExecutionState::new().begin_function_entry_memory();
    for index in 0..private {
        let name = format!("private_{index}");
        state
            .locals
            .set_typed(name.as_str(), value(index), ProgramType::Int32);
    }
    let taken = (0..taken)
        .map(|index| format!("taken_{index}"))
        .collect::<Vec<_>>();
    for name in &taken {
        let slot = SymbolicMemory::local_pointer(name);
        let memory = state
            .memory()
            .clone()
            .with_declared_scalar_block(slot.base.clone(), 4, ProgramType::Int32)
            .with_initialized_call_output(&slot, 4);
        state = state.with_memory(memory);
        state
            .locals
            .set_typed(name.as_str(), value(2), ProgramType::Int32);
    }
    assert_eq!(state.locals.pointer_reachable_slots().count(), taken.len());
    let kept = crate::kernel::ResourceContext::default().unchecked_with_facts(
        taken.iter().filter(|_| held_back).map(|name| {
            ResourceFact::own_automatic_scalar(
                SymbolicMemory::local_pointer(name),
                ProgramType::Int32,
            )
        }),
    );
    let pointer = Address::symbolic(Variable(7_310_001));
    let mut work = 0;
    for write in 0..writes {
        let before = state.locals.clone();
        let memory = state.memory().clone().store(pointer.clone(), value(write));
        state = state.with_memory(memory);
        let (_, refresh) = crate::instrumentation::measure_deterministic_work(|| {
            refresh_locals_a_pointer_may_reach(
                &mut state,
                &pointer,
                &kept,
                &PureFactContext::new(),
            );
        });
        work += refresh;
        for name in &taken {
            assert_eq!(
                state.locals.binding(name.as_str()) == before.binding(name.as_str()),
                held_back
            );
        }
    }
    work
}

#[test]
fn a_write_through_an_unnamed_pointer_ignores_locals_whose_address_is_never_taken() {
    let samples =
        [16, 64, 256, 1024].map(|private| unnamed_pointer_write_work(private, 1, 1, false));
    assert_eq!(samples, [samples[0]; 4], "refresh work: {samples:?}");
}

#[test]
fn a_write_through_an_unnamed_pointer_is_linear_in_address_taken_locals() {
    let samples = [16, 64, 256].map(|taken| unnamed_pointer_write_work(16, taken, 1, false));
    assert!(
        samples[1] <= samples[0] * 5 && samples[2] <= samples[1] * 5,
        "refresh work: {samples:?}"
    );
}

#[test]
fn writes_through_an_unnamed_pointer_do_not_cost_more_after_earlier_ones() {
    let samples = [4, 16, 64].map(|writes| unnamed_pointer_write_work(16, 32, writes, false));
    assert!(
        samples[1] <= samples[0] * 5 && samples[2] <= samples[1] * 5,
        "refresh work: {samples:?}"
    );
}

#[test]
fn a_write_through_an_unnamed_pointer_is_linear_in_the_locals_ownership_keeps() {
    let samples = [16, 64, 256].map(|taken| unnamed_pointer_write_work(16, taken, 1, true));
    assert!(
        samples[1] <= samples[0] * 5 && samples[2] <= samples[1] * 5,
        "refresh work: {samples:?}"
    );
}
