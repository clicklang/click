// Scaling tests of `src/kernel/primitives/memory_construction_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn construction_recording_cost_is_independent_of_state_size() {
    let _session = crate::kernel::VerificationSession::enter();
    let entry = SymbolicMemory::new().with_block("local:entry", 4);
    let mut costs = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut memory = SymbolicMemory::new();
        for i in 0..size {
            memory = memory.store(
                Address::new("local:scale".into(), AddressOffset::constant(i * 4)),
                crate::kernel::test_terms::int32_literal_value(i as u32),
            );
        }
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            let view = memory.with_cells_of(&entry);
            assert!(view.diagnostic_construction().is_some());
            memory.record_diagnostic_transform(
                "diagnostic test",
                vec![SymbolicMemory::new()],
                Vec::new(),
            );
        });
        costs.push(cost);
    }
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}
