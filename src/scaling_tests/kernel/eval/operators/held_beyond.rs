fn holding(
    base: &Address,
    elements: std::ops::Range<u32>,
    mut held: ResourceContext,
) -> ResourceContext {
    for element in elements {
        held = held.unchecked_with_fact(ResourceFact::own_memory(
            MemoryRange::new_with_element_width(
                base.clone(),
                &int32_literal(element),
                &int32_literal(element + 1),
                4,
            ),
        ));
    }
    held
}

fn asks(held: ResourceContext, base: &Address, element: u32) -> (bool, usize) {
    let state = ExecutionState::new().with_resource_context(held);
    let pointer =
        base.offset_by_int32_elements(MachineOperandView::Shared(&int32_literal(element)));
    crate::instrumentation::measure_deterministic_work(|| held_beyond(&state, base, &pointer))
}

/// Cells held in other blocks are not visited, whatever the answer.
#[test]
fn a_step_before_a_held_cell_ignores_cells_of_other_blocks() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(993_000));
        let mut held = holding(&base, 5..6, ResourceContext::new());
        for index in 0..size {
            held = holding(&Address::symbolic(Variable(993_100 + index)), 5..6, held);
        }
        let (inside, hit) = asks(held.clone(), &base, 3);
        let (past, miss) = asks(held, &base, 7);
        assert!(inside && !past);
        samples.push((hit, miss));
    }
    assert!(
        samples.iter().all(|sample| *sample == samples[0]),
        "a step visited cells of other blocks (hit, miss): {samples:?}"
    );
}

/// A miss reads the furthest held cell of the pointer's own block, not each.
#[test]
fn a_step_past_the_held_cells_does_not_visit_them() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(994_000));
        // Every other element, so that no two cells join.
        let mut held = ResourceContext::new();
        for index in 0..size {
            held = holding(&base, 2 * index..2 * index + 1, held);
        }
        let (inside, hit) = asks(held.clone(), &base, 2 * size - 3);
        let (past, miss) = asks(held, &base, 2 * size + 1);
        assert!(inside && !past);
        samples.push((hit, miss));
    }
    assert!(
        samples.iter().all(|sample| *sample == samples[0]),
        "a step visited the cells of its own block (hit, miss): {samples:?}"
    );
}

/// The furthest cell answers only while it is held.
#[test]
fn a_released_cell_no_longer_places_a_step() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::symbolic(Variable(995_000));
    let near = holding(&base, 2..3, ResourceContext::new());
    let far = holding(&base, 8..9, near);
    assert!(asks(far.clone(), &base, 5).0);
    let cell = far
        .memory_facts_in_block(&base.base)
        .find(|fact| {
            fact.memory_range()
                .and_then(MemoryRange::signed_constant_start)
                == Some(8)
        })
        .cloned()
        .unwrap();
    let released = far.without_fact(&cell, &PureFactContext::new()).unwrap();
    assert!(!asks(released.clone(), &base, 5).0);
    assert!(asks(released, &base, 1).0);
}
