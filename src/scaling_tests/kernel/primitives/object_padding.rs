// Scaling tests of `src/kernel/primitives/object_padding.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

/// The work of opening a clause over `count` objects, a field and a gap access,
/// and a store to the gap, beside `unrelated` other parameters' clauses.
fn work(count: u32, unrelated: u64) -> [usize; 4] {
    // A session of its own, so that no case finds another's interned states.
    let _session = crate::kernel::VerificationSession::enter();
    let start = parameter(72_000);
    let mut memory = SymbolicMemory::new();
    for id in 0..unrelated {
        memory = memory.with_object_padding(&parameter(73_000 + id), Some(count), &record());
    }
    let last = start.offset_by_bytes(8 * (count - 1));
    let (_, open) = crate::instrumentation::measure_deterministic_work(|| {
        memory = memory
            .clone()
            .with_object_padding(&start, Some(count), &record());
    });
    let (met, field) = crate::instrumentation::measure_deterministic_work(|| {
        meets(&memory, &last.offset_by_bytes(4), 4)
    });
    assert!(!met);
    let (met, gap) = crate::instrumentation::measure_deterministic_work(|| {
        meets(&memory, &last.offset_by_bytes(1), 1)
    });
    assert!(met);
    let (_, store) = crate::instrumentation::measure_deterministic_work(|| {
        memory.write_padding(&last.offset_by_bytes(1), 3);
    });
    assert!(!meets(&memory, &last.offset_by_bytes(1), 3));
    [open, field, gap, store]
}

#[test]
fn padding_work_is_independent_of_array_length_and_unrelated_clauses() {
    // One entry to start with: the first state of a session costs more.
    let expected = work(1, 1);
    for count in [1, 64, 4096, 1 << 20] {
        for unrelated in [1, 16, 256] {
            assert_eq!(work(count, unrelated), expected, "{count} {unrelated}");
        }
    }
}
