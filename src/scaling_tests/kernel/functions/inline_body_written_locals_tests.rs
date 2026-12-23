// Scaling tests of `src/kernel/functions.rs` (module `inline_body_written_locals_tests`): deterministic
// work measured at several input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// The work of bringing one written local back in step after an inline body,
/// in a frame of `others` address-taken locals the body does not write, after
/// `stores_before` stores by the caller.
fn reread_work(others: u32, stores_before: u32) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let value = crate::kernel::test_terms::int32_literal_value;
    let mut state = ExecutionState::new().begin_function_entry_memory();
    let names = std::iter::once("written".to_owned())
        .chain((0..others).map(|index| format!("other_{index}")))
        .collect::<Vec<_>>();
    for name in &names {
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
    let store = |state: &mut ExecutionState, name: &str, stored: u32| {
        let slot = SymbolicMemory::local_pointer(name);
        let memory = state.memory().clone().store(slot, value(stored));
        state.set_memory(memory);
    };
    for index in 0..stores_before {
        store(&mut state, "written", index);
    }
    let mut returned = state.clone();
    store(&mut returned, "written", 7);
    let entry = state.path_link().clone();
    let mut caller = state
        .clone()
        .with_memory_continuing(&returned, returned.memory().clone());
    let written = SymbolicMemory::local_pointer("written");
    let unread = caller.sync_changed_scalar_locals(state.memory());
    assert!(unread.is_empty());
    let before = caller.locals.clone();
    let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
        reread_locals_an_inline_body_wrote(
            &mut caller,
            &entry,
            &returned,
            vec![written.clone()],
            &PureFactContext::new(),
        );
    });
    for name in &names[1..] {
        assert_eq!(
            caller.locals.binding(name.as_str()),
            before.binding(name.as_str())
        );
    }
    work
}

#[test]
fn rereading_after_an_inline_body_ignores_the_locals_it_does_not_write() {
    let samples = [16, 64, 256, 1024].map(|others| reread_work(others, 1));
    assert!(samples[0] > 0);
    assert_eq!(samples, [samples[0]; 4], "reread work: {samples:?}");
}

#[test]
fn rereading_after_an_inline_body_ignores_the_callers_earlier_stores() {
    let samples = [16, 64, 256, 1024].map(|stores| reread_work(4, stores));
    assert!(samples[0] > 0);
    assert_eq!(samples, [samples[0]; 4], "reread work: {samples:?}");
}
