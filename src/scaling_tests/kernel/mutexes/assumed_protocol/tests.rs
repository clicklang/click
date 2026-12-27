// Scaling tests of `src/kernel/mutexes/assumed_protocol.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn abstract_protocol_transitions_ignore_unrelated_resource_frames() {
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let (mut state, protocol) = input();
        for index in 0..size {
            state.resources =
                state
                    .resources
                    .unchecked_with_fact(ResourceFact::own(Resource::Token {
                        name: format!("frame{index}"),
                        arguments: vec![].into(),
                    }));
        }
        let ((returned, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let (held, guard) = protocol.acquire(&state, &assumptions).unwrap();
                let released = protocol.release(&held.state, &guard, &assumptions).unwrap();
                protocol.check_return(&released.state).unwrap();
                released
            })
        });
        assert_eq!(returned.state.resources.facts().len(), size + 1);
        samples.push((work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= pair[0].0 * 2 + 1 && pair[1].1 <= pair[0].1 * 2 + 1,
            "abstract protocol scans unrelated resources: {samples:?}"
        );
    }
}

#[test]
fn opaque_runtime_transitions_ignore_unrelated_resource_frames() {
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let (mut state, protocol) = input();
        for index in 0..size {
            state.resources =
                state
                    .resources
                    .unchecked_with_fact(ResourceFact::own(Resource::Token {
                        name: format!("frame{index}"),
                        arguments: vec![].into(),
                    }));
        }
        let ((returned, work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let (held, _) =
                    opaque_runtime_transition(&state, protocol.mutex(), true, &assumptions)
                        .unwrap();
                let (released, _) =
                    opaque_runtime_transition(&held, protocol.mutex(), false, &assumptions)
                        .unwrap();
                protocol.check_return(&released).unwrap();
                released
            })
        });
        assert_eq!(returned.resources.facts().len(), size + 1);
        samples.push((work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= pair[0].0 * 2 + 1 && pair[1].1 <= pair[0].1 * 2 + 1,
            "opaque runtime transition scans unrelated resources: {samples:?}"
        );
    }
}

#[test]
fn typed_acquisition_forgets_its_payload_without_visiting_other_owned_cells() {
    typed_acquisition_work(true);
}

/// A payload whose place is read from memory is forgotten as everything the
/// thread does not own.
#[test]
fn typed_acquisition_forgets_unnamed_memory_without_visiting_owned_cells() {
    typed_acquisition_work(false);
}

fn typed_acquisition_work(named: bool) {
    use crate::kernel::{
        CompositeResourceDefinition, InstanceId, MemorySegment, ProgramExpression,
        ProgramParameter, ProgramValue, ResourceSpec, int32,
    };
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let (mut state, protocol, fieldless) = typed_input();
        let definition = CompositeResourceDefinition::new(
            "counter_state",
            vec![ProgramParameter::new(
                "p",
                ProgramValue::pointer(protocol.mutex().clone()).program_type(),
            )],
            None,
            false,
            vec![ResourceSpec::owned_memory(MemorySegment::new(
                ProgramExpression::Variable("p".into()),
                ProgramExpression::value(int32(0)),
                ProgramExpression::value(int32(1)),
            ))],
            vec![],
        )
        .with_instance_schema(fieldless.instance_field_schema().cloned());
        let mut definitions = [definition];
        if named {
            crate::kernel::propagate_body_reach(&mut definitions);
            crate::kernel::owned_footprint_reach::propagate_owned_footprint_reach(&mut definitions);
        }
        let [definition] = definitions;
        assert_eq!(definition.footprint_reads_memory(), !named);
        let mut memory = state.memory().clone();
        for index in 0..size {
            let cell = Address::new(
                format!("unrelated-{index}").into(),
                crate::kernel::AddressOffset::constant(0),
            );
            memory = memory
                .with_block(cell.base.clone(), 4)
                .store(cell.clone(), int32(7));
            state.resources = state
                .resources
                .unchecked_with_fact(ResourceFact::own_memory(
                    crate::kernel::test_terms::int32_literal_range(cell, 0, 1),
                ));
        }
        let state = state.with_memory(memory);
        let mut budget = crate::kernel::ExecutionBudget::new();
        let mut acquire = |state: &ExecutionState, instance| {
            protocol
                .acquire_with_payload(
                    state,
                    &assumptions,
                    Some(&definition),
                    &[definition.clone()].into(),
                    Some(InstanceId::from_variable(Variable(instance))),
                    &mut budget,
                    super::super::ProtocolSite::Own,
                )
                .unwrap()
        };
        // The first acquisition files each cell written so far under its
        // owner, once. Later ones pay only for what changed since.
        let ((first, _), filing) =
            crate::instrumentation::measure_deterministic_work(|| acquire(&state, 810));
        assert_eq!(first.forgotten.len(), 1, "the payload is forgotten");
        assert_eq!(first.forgotten[0].is_unnamed_footprint(), !named);
        assert_ne!(first.state.memory(), state.memory());
        let again = state.clone().with_memory(first.state.memory().clone());
        let ((second, _), work) =
            crate::instrumentation::measure_deterministic_work(|| acquire(&again, 811));
        assert_ne!(second.state.memory(), again.memory());
        samples.push((size, filing, work));
    }
    println!("typed acquisition work: {samples:?}");
    let (_, _, least) = samples[0];
    assert!(
        samples
            .iter()
            .all(|(size, filing, work)| *work <= least + 8 && *filing <= 16 * size),
        "acquisition visits unrelated cells: {samples:?}"
    );
}
