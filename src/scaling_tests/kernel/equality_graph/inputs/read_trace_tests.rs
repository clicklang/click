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

/// A graph fork after a read definition inherits the checked union and
/// diagnostic history in constant work, regardless of unrelated inputs.
#[test]
fn a_late_read_definition_forks_in_constant_work() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        for index in 0..size {
            graph.add_equality(&pointer(303_000 + index * 2), &pointer(303_001 + index * 2));
        }
        let read = pointer(309_000);
        let earlier = graph.clone();
        // Register the name before its definition arrives.
        assert!(!earlier.are_equal(&read, &pointer(309_001)));
        let memory = crate::kernel::intern_memory(crate::kernel::SymbolicMemory::new());
        let site = crate::kernel::ProgramPoint::at(&memory);
        let cell = Address::new("cells".into(), AddressOffset::constant(0));
        graph.register_pointer_read_definition_at(&read, &site, &cell);
        let application = Address::loaded_value_at(&site, &cell);
        assert!(graph.are_equal(&read, &application));
        assert!(graph.input_key() != earlier.input_key());
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let fork = graph.clone();
            assert!(graph.input_key() == fork.input_key());
            assert!(fork.are_equal(&read, &application));
        });
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}
