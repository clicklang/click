// Scaling tests of `src/kernel/tests/iterated_ownership_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn opening_one_slot_is_constant_in_the_range_size() {
    let mut samples = Vec::new();
    for size in SIZES {
        let state = cells_state(size, size);
        let (taken, work) = crate::instrumentation::measure_deterministic_work(|| {
            open_slot(&state, size, size / 2)
        });
        taken.expect("the middle cell is free");
        samples.push((size, work));
    }
    assert_constant_plus_log("taking one element", &samples, 4.0);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn a_loop_taking_m_elements_is_linear_in_m() {
    let capacity = 8192;
    let mut samples = Vec::new();
    for claimed in LOOP_SIZES {
        let state = cells_state(capacity, claimed);
        let (claimed_state, work) = crate::instrumentation::measure_deterministic_work(|| {
            (0..claimed).try_fold(state.clone(), |state, index| {
                store_guard(&open_slot(&state, capacity, index)?, index, 1)
            })
        });
        let claimed_state = claimed_state.expect("every free cell can be claimed");
        assert!(held_fact(&claimed_state).holes().is_empty());
        samples.push((claimed, work));
    }
    eprintln!("claiming M elements (M, units): {samples:?}");
    for [(small, small_work), (large, large_work)] in samples.array_windows() {
        // Twice the elements may cost at most two and a half times the
        // work: a quadratic loop would cost four.
        let ratio = *large_work as f64 / *small_work as f64;
        let elements = f64::from(*large) / f64::from(*small);
        assert!(
            ratio <= elements * 1.25,
            "claiming {large} elements charged {large_work} units against {small_work} for \
             {small}: growth {ratio:.2} for {elements}x the elements ({samples:?})"
        );
    }
}

#[test]
fn separation_from_an_unrelated_range_is_constant_in_the_range_size() {
    let mut samples = Vec::new();
    for size in SIZES {
        let fact = Resource::iterated(cells_fact(size));
        let unrelated = Resource::Memory(range(UNRELATED, 0, 4));
        let assumptions = PureFactContext::new();
        let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
            assumptions.proves_resource_separate(&fact, &unrelated)
        });
        assert!(separate, "a range in another block is separate");
        samples.push((size, work));
    }
    assert_constant_plus_log("separation from an unrelated range", &samples, 2.0);
    // A range that may hold an element is never proved separate.
    let fact = Resource::iterated(cells_fact(16));
    assert!(
        !PureFactContext::new()
            .proves_resource_separate(&fact, &Resource::Memory(range(DATA, 3, 4)))
    );
}

#[test]
fn unfolding_the_declaring_resource_is_constant_in_the_range_size() {
    let definitions = cells_definition();
    let mut samples = Vec::new();
    for size in SIZES {
        let folded = ResourceFact::own(Resource::Composite {
            name: "cells".into(),
            arguments: vec![
                crate::kernel::test_terms::int32_pointer(heap_base(DATA)).into(),
                crate::kernel::test_terms::int32_pointer(heap_base(OCCUPIED)).into(),
                int32(size).into(),
            ]
            .into(),
        });
        let context = ResourceContext::new().unchecked_with_fact(folded.clone());
        let memory = SymbolicMemory::new();
        let assumptions = PureFactContext::new();
        let (expanded, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::functions::expand_composite_resource_fact(
                &context,
                &folded,
                &definitions,
                &crate::kernel::ProgramPoint::of_memory(&memory),
                &assumptions,
            )
        });
        let expanded = expanded.expect("the body expands");
        assert!(
            expanded.contains_exact_representation(&ResourceFact::own(Resource::iterated(
                cells_fact(size)
            )))
        );
        // Folding is the same exchange read backwards: the folded head is
        // what remains once the exposed body is consumed.
        let folded_again = expanded
            .clone()
            .without_fact(
                &ResourceFact::own(Resource::iterated(cells_fact(size))),
                &assumptions,
            )
            .and_then(|context| {
                context.without_fact(
                    &ResourceFact::own_memory(range(OCCUPIED, 0, size)),
                    &assumptions,
                )
            })
            .expect("the exposed body can be consumed");
        assert!(folded_again.is_empty());
        samples.push((size, work));
    }
    assert_constant_plus_log("unfolding the declaring resource", &samples, 4.0);
}

#[test]
fn closing_one_slot_is_constant_in_the_range_size() {
    let mut samples = Vec::new();
    for size in SIZES {
        let state = cells_state(size, size);
        let taken = open_slot(&state, size, size / 2).expect("the middle cell is free");
        let (returned, work) = crate::instrumentation::measure_deterministic_work(|| {
            close_slot(&taken, size, size / 2)
        });
        let returned = returned.expect("the taken cell can be returned");
        assert!(held_fact(&returned).holes().is_empty());
        samples.push((size, work));
    }
    assert_constant_plus_log("giving one element", &samples, 4.0);
}

/// `cells_state` beside `unrelated` owned ranges, one per other block: the
/// ambient holdings a simple step must not scan.
fn cells_state_beside_unrelated_ranges(capacity: u32, unrelated: u32) -> ExecutionState {
    let state = cells_state(capacity, capacity);
    let resources = (0..unrelated).fold(state.resources().clone(), |resources, index| {
        resources.unchecked_with_fact(ResourceFact::own_memory(range(
            UNRELATED + 10 + u64::from(index),
            0,
            4,
        )))
    });
    state.with_resource_context(resources)
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn opening_and_closing_one_slot_is_constant_in_unrelated_owned_ranges() {
    let mut taking = Vec::new();
    let mut giving = Vec::new();
    for unrelated in SIZES {
        let state = cells_state_beside_unrelated_ranges(64, unrelated);
        let (taken, work) =
            crate::instrumentation::measure_deterministic_work(|| open_slot(&state, 64, 32));
        let taken = taken.expect("the middle cell is free");
        taking.push((unrelated, work));
        let (returned, work) =
            crate::instrumentation::measure_deterministic_work(|| close_slot(&taken, 64, 32));
        assert!(
            held_fact(&returned.expect("the taken cell can be returned"))
                .holes()
                .is_empty()
        );
        giving.push((unrelated, work));
    }
    assert_constant_plus_log("taking one element beside unrelated ranges", &taking, 4.0);
    assert_constant_plus_log("giving one element beside unrelated ranges", &giving, 4.0);
}

/// A write in one block visits the facts filed under it and the facts whose
/// blocks a pointer value names, never the facts of other declared objects.
#[test]
fn a_guard_store_skips_facts_of_other_declared_objects() {
    let written = SymbolicMemory::global_pointer("iterated-written");
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for unrelated in SIZES {
        let resources = ResourceContext::new().unchecked_with_facts((0..unrelated).map(|index| {
            fact_guarded_at(SymbolicMemory::global_pointer(format!(
                "iterated-unrelated-{index}"
            )))
        }));
        let state = ExecutionState::new().with_resource_context(resources);
        let after = state
            .memory()
            .clone()
            .store(written.clone(), int32_value(0));
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::plan_iterated_guard_store(
                &state,
                &written,
                &int32_value(0).into(),
                &assumptions,
            )
            .expect("no fact is guarded by the written object");
            state.resources().clone().invalidate_iterated_facts(
                state.memory(),
                &after,
                false,
                None,
                None,
            )
        });
        assert!(kept.has_iterated_facts());
        samples.push((unrelated, work));
    }
    assert_constant_plus_log("a store beside unrelated facts", &samples, 4.0);
}

/// The cells an opened range seeds are one run. A run over the guard cells
/// drops the fact at its first changed cell, and a run elsewhere has no fact
/// to judge, so neither reads the rest of the run.
#[test]
fn seeded_guard_cells_are_read_only_while_a_fact_is_left_to_judge() {
    let source = crate::kernel::intern_memory(SymbolicMemory::new());
    for (written, keeps) in [(OCCUPIED, false), (UNRELATED, true)] {
        let mut samples = Vec::new();
        for size in SIZES {
            let resources = ResourceContext::new()
                .unchecked_with_fact(ResourceFact::own(Resource::iterated(cells_fact(size))));
            let before = SymbolicMemory::new();
            let after = before.clone().with_seeded_cells(
                heap_base(written),
                4,
                ProgramType::Int32,
                0,
                size,
                source.clone(),
            );
            let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
                resources.invalidate_iterated_facts(&before, &after, false, None, None)
            });
            assert_eq!(kept.has_iterated_facts(), keeps);
            samples.push((size, work));
        }
        assert_constant_plus_log("a seeded run", &samples, 4.0);
    }
}
