// Scaling tests of `src/kernel/tests/wide_scalar_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn wide_scalar_observation_work_scales_with_explicit_values() {
    let mut samples = Vec::new();
    for size in [16, 64, 256, 1024] {
        let (observations, work) = crate::instrumentation::measure_deterministic_work(|| {
            (0..size)
                .map(|index| {
                    IntegerTerm::from_machine(
                        MachineIntegerType::UInt128,
                        crate::kernel::test_terms::view(
                            &crate::kernel::test_terms::machine_variable(
                                MachineIntegerType::UInt128,
                                Variable(149_000 + index),
                            ),
                        ),
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(observations.len(), size as usize);
        assert!(
            work >= size as usize && work <= 32 * size as usize,
            "{size}: {work}"
        );
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= 4 * pair[0] + 32, "{samples:?}");
    }
}

#[test]
fn wide_scalar_root_validation_does_not_scan_operand_trees() {
    for size in [16, 64, 256, 1024] {
        let mut term = crate::kernel::test_terms::uint64_var(Variable(148_006));
        for _ in 0..size {
            term = crate::kernel::test_terms::binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                term,
                uint64_literal(1),
            );
        }
        let (accepted, work) = crate::instrumentation::measure_deterministic_work(|| {
            MachineIntegerType::UInt128.accepts_wide_operand(crate::kernel::test_terms::view(&term))
        });
        assert!(!accepted);
        // The typed query skips the one charge of the native adapter.
        assert_eq!(work, 0);
    }
}

#[test]
fn wide_cached_load_canonicalization_ignores_unrelated_cells() {
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let pointer = Address::new("wide-cached-scaling".into(), AddressOffset::constant(0));
        let bits = uint64_literal(0x1_0000_0001);
        let mut memory = SymbolicMemory::new().with_block("wide-cached-scaling", (count + 1) * 8);
        for index in 1..=count {
            memory = memory.store(
                pointer.offset_by_bytes(index * 8),
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(index as u64)),
            );
        }
        memory = memory.store(
            pointer.clone(),
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(bits.clone())),
        );
        let load = read_root(
            MachineIntegerType::UInt64,
            ProgramPoint::at(&intern_memory(memory)),
            pointer,
            LoadKind::Bits64,
        );
        crate::kernel::memory_history::clear_canonical_form_caches();
        crate::kernel::memory_history::reset_atomic_canonicalization_term_visits();
        let (result, work) = crate::persistent::measure_persistent_work(|| {
            crate::kernel::memory_history::structural_root(&load)
        });
        assert_eq!(result, bits);
        samples.push((
            crate::kernel::memory_history::atomic_canonicalization_term_visits(),
            work,
        ));
    }
    assert!(
        samples.iter().all(|(visits, _)| *visits == samples[0].0),
        "{samples:?}"
    );
    assert!(samples[2].1 <= samples[0].1 * 4 + 32, "{samples:?}");
}

// A named call drops the cache of a stored wide value behind a loaded pointer.
// Its selected alias must recover all eight bytes, without consulting unrelated
// cells or admitting a withdrawn alias, different read kind, or partial write.

// Read-value normalization is a bounded local rule, not a scan back through
// an arbitrarily long sequence of calls. Missing a checkpoint must refuse
// with fixed work as the unselected history grows.
#[test]
fn selected_wide_read_value_bounds_unselected_call_history() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::symbolic(Variable(81_100));
    let owner = Address::symbolic(Variable(81_101));
    let callee = Address::symbolic(Variable(81_102));
    let selected = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&pointer.clone(), &owner.clone()),
        true,
    );
    let kept = CallKeptOwnership::new(
        ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own_memory(memory_range(owner, 0, 2))),
        CallKeptRanges::new(ResourceContext::new(), Vec::new(), None),
        &selected,
    );
    let bits = uint64_literal(7);
    let mut previous = None;
    for count in [128, 256, 512] {
        let mut memory = SymbolicMemory::new().store(
            pointer.clone(),
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(bits.clone())),
        );
        for index in 0..count {
            memory = memory.with_call_memory_havoc(
                Variable(82_000 + index),
                &[memory_range(callee.clone(), 0, 2)],
                &selected,
                Some(&kept),
            );
        }
        let load = read_root(
            MachineIntegerType::UInt64,
            ProgramPoint::at(&intern_memory(memory)),
            pointer.clone(),
            LoadKind::Bits64,
        );
        crate::kernel::memory_history::clear_canonical_form_caches();
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::memory_history::wide_read_has_recorded_value(&load, &bits, &selected)
        });
        assert!(
            !found,
            "history of {count} calls needs an explicit checkpoint"
        );
        if let Some(previous) = previous {
            assert!(work <= previous + 64, "{count}: {work} after {previous}");
        }
        previous = Some(work);
    }
}

// A named-call cache may give two aliases different recorded read states.
// Congruence must retain all eight bytes, reject overwritten histories, and
// avoid visiting unrelated cells or selected facts.
