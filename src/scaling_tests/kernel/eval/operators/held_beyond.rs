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

/// A miss visits each cell held in the pointer's own block once.
#[test]
fn a_step_past_the_held_cells_visits_its_own_block_once() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(994_000));
        // Every other element, so that no two cells join.
        let mut held = ResourceContext::new();
        for index in 0..size {
            held = holding(&base, 2 * index..2 * index + 1, held);
        }
        let (past, miss) = asks(held, &base, 2 * size + 1);
        assert!(!past);
        samples.push((size as usize, miss));
    }
    let per_cell = samples[0].1.div_ceil(samples[0].0);
    assert!(
        samples.iter().all(|(size, work)| *work <= size * per_cell),
        "a step's own block was visited more than once (cells, work): {samples:?}"
    );
}
