// Scaling tests of `src/kernel/eval/memory_loads.rs` (module `canonical_root_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// `canonical_root` walks the queried root once per node: its work grows
/// with the term's depth and is the same however many unrelated cells the
/// read's state stores and however many unrelated roots were canonicalized
/// before it.
#[test]
fn canonical_root_work_is_linear_in_depth_and_flat_in_unrelated_state() {
    let format = MachineIntegerType::UInt64;
    let query = |depth: u32, unrelated: u32| {
        let _session = VerificationSession::enter();
        let (cell, _, stored) = stored_states("canonical-root-scale", unrelated);
        // Unrelated roots fill the memo before the measured query.
        for index in 0..unrelated {
            let other = read(&stored, &cell.offset_by_bytes(8 * (index + 2)));
            canonical_root(&KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [other, KernelTerm::machine_word(format, index.into())],
            ));
        }
        let mut term = read(&stored, &cell);
        for level in 0..depth {
            term = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [
                    term,
                    KernelTerm::machine_word(format, (1_000 + level).into()),
                ],
            );
        }
        let (canonical, work) =
            crate::instrumentation::measure_deterministic_work(|| canonical_root(&term));
        assert_ne!(canonical, term, "the stored read resolves");
        work
    };
    let sizes = [4_u32, 16, 64, 256];
    let flat = sizes.map(|unrelated| query(16, unrelated));
    assert!(
        flat.iter().all(|work| *work == flat[0]),
        "work per query grows with unrelated state: {flat:?}"
    );
    let deep = sizes.map(|depth| query(depth, 4));
    for (depth, work) in sizes.iter().zip(deep) {
        assert!(
            work <= *depth as usize * deep[0].div_ceil(sizes[0] as usize) * 2,
            "work is not linear in depth: {:?}",
            sizes.iter().zip(deep).collect::<Vec<_>>()
        );
    }
    eprintln!("canonical_root work: unrelated {flat:?}, depth {deep:?}");
}

/// The root walk charges no more deterministic work than the written passes
/// charge for the exported term, at every size: each level holds a stored
/// read, an unresolved read under a comparison guard and a Boolean cast.
#[test]
fn canonical_root_charges_no_more_than_the_written_passes() {
    let format = MachineIntegerType::UInt64;
    let build = |depth: u32| {
        let (cell, entry, stored) = stored_states("canonical-root-charge", 0);
        let resolved = read(&stored, &cell);
        let unresolved = read(&entry, &cell.offset_by_bytes(8));
        let mut term = resolved.clone();
        for level in 0..depth {
            let guard = KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessThan,
                [
                    unresolved.clone(),
                    KernelTerm::machine_word(format, level.into()),
                ],
            );
            let cast = KernelTerm::bool_cast(format, guard.clone()).unwrap();
            let arm = KernelTerm::machine_if_shared(
                format,
                [
                    guard,
                    resolved.clone(),
                    KernelTerm::machine_word(format, (2_000 + level).into()),
                ],
            );
            term = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [
                    term,
                    KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [arm, cast]),
                ],
            );
        }
        term
    };
    let mut charges = Vec::new();
    for depth in [4_u32, 16, 64] {
        let root_work = {
            let _session = VerificationSession::enter();
            let term = build(depth);
            crate::instrumentation::measure_deterministic_work(|| canonical_root(&term)).1
        };
        let written_work = {
            let _session = VerificationSession::enter();
            let term = written(&build(depth));
            crate::instrumentation::measure_deterministic_work(|| canonical_term(&term)).1
        };
        charges.push((depth, root_work, written_work));
    }
    eprintln!("canonical_root charges (depth, root, written): {charges:?}");
    assert!(
        charges.iter().all(|(_, root, written)| root <= written),
        "the root walk charges more than the written passes: {charges:?}"
    );
}
