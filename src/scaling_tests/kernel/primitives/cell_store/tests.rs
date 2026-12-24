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

#[test]
fn seeding_beside_an_overlapping_run_does_not_visit_its_elements() {
    // `views p[1..n]` seeds its cells from element 1 on, over cells the entry
    // state already holds from another base spelling of the same line.
    let mut samples = Vec::new();
    for count in [16u32, 256, 4_096, 65_536, 1 << 24] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(1_047_210));
        let source = crate::kernel::intern_memory(SymbolicMemory::new());
        let held = SymbolicMemory::new().with_seeded_cells(
            base.offset_by_bytes(4),
            4,
            ProgramType::Int32,
            0,
            count - 1,
            source.clone(),
        );
        for (first, live) in [(0, 1), (1, 0)] {
            let (seeded, work) = crate::instrumentation::measure_deterministic_work(|| {
                held.clone().with_seeded_cells(
                    base.clone(),
                    4,
                    ProgramType::Int32,
                    first,
                    count,
                    source.clone(),
                )
            });
            let added =
                seeded.cells.runs().map(CellRun::live_count).sum::<u64>() - u64::from(count - 1);
            assert_eq!(added, live, "only element 0 is new");
            samples.push((first, count, work));
        }
    }
    for first in [0, 1] {
        let works = samples
            .iter()
            .filter(|sample| sample.0 == first)
            .map(|sample| sample.2)
            .collect::<Vec<_>>();
        assert!(
            works.iter().all(|work| *work <= works[0] + 4),
            "seeding must not visit the elements of the run it overlaps: {samples:?}"
        );
    }
}

#[test]
fn shared_window_work_follows_the_holes_inside_the_window() {
    let mut samples = Vec::new();
    for outside in [0u32, 16, 256, 4_096] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(1_047_211));
        let mut holes = IndexIntervals::default();
        holes.insert(3);
        for hole in 0..outside {
            holes.insert(100 + 2 * hole);
        }
        let run = |base: Address, count: u32, holes: IndexIntervals| {
            CellRun::constant(
                base,
                4,
                ProgramType::Int32,
                count,
                crate::kernel::test_terms::int32_literal_value(0),
                holes,
            )
        };
        let held = run(base.clone(), 10_000, holes);
        let probe = run(base.offset_by_bytes(4), 8, IndexIntervals::default());
        let (shared, work) = crate::instrumentation::measure_deterministic_work(|| {
            held.live_intervals_shared_with(&probe, 0)
        });
        assert_eq!(shared, Some(vec![(0, 2), (3, 8)]));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "holes outside the window must cost nothing: {samples:?}"
    );
}
