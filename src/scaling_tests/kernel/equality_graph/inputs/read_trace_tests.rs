// Scaling tests of `src/kernel/equality_graph/inputs.rs` (module `read_trace_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn admitted_read_trace_walks_only_the_selected_delta() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let mut graph = EqualityGraph::default();
        for index in 0..size {
            graph.add_equality(&pointer(301_000 + index * 2), &pointer(301_001 + index * 2));
        }
        let checkpoint = graph.read_equality_checkpoint();
        graph.add_checked_read_equality(&pointer(302_000), &pointer(302_001));
        graph.add_equality(&pointer(302_002), &pointer(302_003));
        let (delta, work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.read_equalities_since(&checkpoint)
        });
        assert_eq!(
            delta.equalities,
            vec![equality(pointer(302_000), pointer(302_001))]
        );
        samples.push(work);
    }
    // Two history entries visited and one returned equality constructed.
    assert_eq!(samples, vec![3, 3, 3]);
}

/// A read definition can reach the shared table after a resource index's
/// graph registered that read; the index's graph then never derives it. The
/// source logs the definition when it derives it, so appending the source's
/// inputs reproduces it, at constant cost as unrelated inputs grow.
#[test]
fn a_read_definition_derived_after_an_index_registered_the_read_replays_in_constant_work() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        for index in 0..size {
            graph.add_equality(&pointer(303_000 + index * 2), &pointer(303_001 + index * 2));
        }
        let read = pointer(309_000);
        let mut index = graph.clone().for_resource_index();
        // The index registers the read before any definition exists.
        assert!(!index.are_equal(&read, &pointer(309_001)));
        let memory = crate::kernel::intern_memory(crate::kernel::SymbolicMemory::new());
        let site = crate::kernel::ProgramPoint::at(&memory);
        let cell = Address::new("cells".into(), AddressOffset::constant(0));
        graph.register_pointer_read_definition_at(&read, &site, &cell);
        let application = Address::loaded_value_at(&site, &cell);
        assert!(graph.are_equal(&read, &application));
        // Deriving the definition logged it: the source's inputs moved on.
        assert!(graph.input_key() != index.input_key());
        let (appended, work) =
            crate::instrumentation::measure_deterministic_work(|| index.append_inputs_from(&graph));
        assert!(appended);
        assert!(graph.input_key() == index.input_key());
        assert!(index.are_equal(&read, &application));
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}
