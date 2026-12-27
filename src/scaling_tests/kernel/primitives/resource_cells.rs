// Scaling tests of `src/kernel/primitives/resource_cells.rs`: deterministic
// work measured at several input sizes. Included into its `scaling_tests`
// module; see "Scaling tests" in `docs/internals/testing.md`.

#[test]
fn naming_beside_equalities_to_written_storage_visits_neither_elements_nor_unrelated_facts() {
    let mut samples = Vec::new();
    for (count, unrelated) in [(4, 0), (64, 32), (65_536, 512)] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = unplaced_pointer(934_000);
        let mut facts = PureFactContext::new();
        for index in 0..unrelated {
            facts = stating_equal(
                facts,
                &unplaced_pointer(935_000 + index),
                &unplaced_pointer(936_000 + index),
            );
        }
        for byte in [0, 1] {
            let other = unplaced_pointer(934_001 + u64::from(byte));
            facts = stating_equal(facts, &pointer.offset_by_bytes(byte), &other);
        }
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory);
        let (named, work) = crate::instrumentation::measure_deterministic_work(|| {
            name_bytes(&point, &memory, &pointer, count, &facts)
        });
        assert!(
            named
                .known_value(&pointer.offset_by_bytes(count - 1))
                .is_some()
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}

/// The cells an unfold names are looked up under their own pointer and the
/// ones equal to it, however many other parameters hold unwritten bytes.
#[test]
fn naming_does_not_visit_unwritten_objects_under_unrelated_parameters() {
    let mut samples = Vec::new();
    for unrelated in [1, 8, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let parameter = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(crate::kernel::Variable(id)),
            )
        };
        let (pointer, unwritten) = (parameter(937_000), parameter(937_001));
        let facts = stating_equal(
            PureFactContext::new(),
            &pointer.offset_by_bytes(2),
            &unwritten,
        );
        let mut memory = SymbolicMemory::new().with_uninitialized_object(unwritten, 1);
        for index in 0..unrelated {
            memory = memory.with_uninitialized_object(parameter(938_000 + index), 4);
        }
        let point = ProgramPoint::starting_at(&memory);
        let (named, work) = crate::instrumentation::measure_deterministic_work(|| {
            name_bytes(&point, &memory, &pointer, 4, &facts)
        });
        assert!(named.known_value(&pointer.offset_by_bytes(2)).is_none());
        assert!(named.known_value(&pointer.offset_by_bytes(1)).is_some());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}

#[test]
fn naming_beside_an_unwritten_object_does_not_visit_unrelated_facts() {
    let mut samples = Vec::new();
    for unrelated in [0, 32, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let parameter = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(crate::kernel::Variable(id)),
            )
        };
        let (pointer, unwritten) = (parameter(937_000), parameter(937_001));
        let mut facts = stating_equal(
            PureFactContext::new(),
            &pointer.offset_by_bytes(2),
            &unwritten,
        );
        for index in 0..unrelated {
            let (left, right) = (parameter(938_000 + index), parameter(939_000 + index));
            facts = stating_equal(facts, &left, &right);
        }
        let memory = SymbolicMemory::new().with_uninitialized_object(unwritten, 1);
        let point = ProgramPoint::starting_at(&memory);
        let (named, work) = crate::instrumentation::measure_deterministic_work(|| {
            name_bytes(&point, &memory, &pointer, 4, &facts)
        });
        assert!(named.known_value(&pointer.offset_by_bytes(2)).is_none());
        assert!(named.known_value(&pointer.offset_by_bytes(1)).is_some());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}
