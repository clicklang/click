// Scaling tests of `src/kernel/primitives/cell_store.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn retained_run_reads_keep_their_source_point_without_scanning_the_run() {
    let mut samples = Vec::new();
    for count in [16, 64, 65, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = constant(&AddressBase::from("cell-store-source-99"), 0);
        let memory = SymbolicMemory::new().with_block(base.base.clone(), 4 * count);
        let source = crate::kernel::ExecutionState::new()
            .with_memory(memory)
            .begin_function_entry_memory()
            .program_point();
        let source_id = source.id().expect("run source has a program point");
        let run = CellRun::new_at(
            base.clone(),
            4,
            ProgramType::Int32,
            count,
            source,
            RunValueMode::Load,
            IndexIntervals::default(),
        );
        let first = run.value(0);
        let ProgramValue::Int32(word) = &first else {
            panic!("a seeded scalar names its source load");
        };
        let (point, address, _) = word
            .operand_view()
            .written_read_parts()
            .expect("source load");
        assert_eq!(point.read_version_id(), Some(source_id));
        assert_eq!(address, &base);
        crate::kernel::eval::begin_load_origin_epoch();
        assert_eq!(run.value(0), first);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..16 {
                assert_eq!(run.value(0), first);
            }
        });
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work == samples[0].1),
        "repeated seeded reads must not scan the run: {samples:?}"
    );
}
