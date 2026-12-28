// Scaling tests of `src/kernel/primitives/memory_state.rs` (module `call_havoc_local_retention_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn local_initialization_havoc_checks_scale_with_changed_cells() {
    let target = Address::new("local:target".into(), AddressOffset::constant(0));
    let range = crate::kernel::test_terms::int32_width_range(target.clone(), 0, 4, 1);
    let facts = PureFactContext::new();
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut before = SymbolicMemory::new()
            .with_block(target.base.clone(), 8)
            .store(
                target.clone(),
                crate::kernel::test_terms::int32_literal_value(7),
            );
        for index in 0..count {
            let pointer = Address::new(
                format!("local:ambient-{index}").into(),
                AddressOffset::constant(0),
            );
            std::sync::Arc::make_mut(&mut before.heap)
                .initialized
                .record(&pointer, 4);
        }
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            let after = before.clone().with_call_memory_havoc(
                Variable(944_017),
                std::slice::from_ref(&range),
                &facts,
                None,
            );
            after.matches_call_memory_havoc_result(
                &before,
                std::slice::from_ref(&range),
                &facts,
                None,
            )
        });
        assert!(checked);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 4 + 128),
        "ambient initialization scan: {samples:?}"
    );
}

#[test]
fn one_byte_call_havoc_ignores_disjoint_cells_in_its_block() {
    for retain_frame in [false, true] {
        let facts = PureFactContext::new();
        let kept = retain_frame.then(|| {
            CallKeptOwnership::new(
                ResourceContext::new(),
                CallKeptRanges::new(ResourceContext::new(), Vec::new(), None),
                &facts,
            )
        });
        let at = |offset| Address::new("local:byte-havoc".into(), AddressOffset::constant(offset));
        // The call writes byte 33. The cached word at byte 32 overlaps even
        // though its starting address lies before the write range.
        let range = crate::kernel::test_terms::int32_width_range(at(4), 29, 30, 1);
        let ranges = std::slice::from_ref(&range);
        let value = crate::kernel::test_terms::int32_literal_value(7);
        let mut samples = Vec::new();

        for count in [4, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut before = SymbolicMemory::new()
                .with_block(at(0).base.clone(), 2048)
                .store(at(0), value.clone())
                .store(at(32), value.clone())
                .store(at(36), value.clone());
            for i in 0..count {
                before = before.store(at(64 + 4 * i), value.clone());
            }

            let transition = || {
                let after = before.clone().with_call_memory_havoc(
                    Variable(944_019),
                    ranges,
                    &facts,
                    kept.as_ref(),
                );
                assert!(after.matches_call_memory_havoc_result(
                    &before,
                    ranges,
                    &facts,
                    kept.as_ref(),
                ));
                after
            };
            let (after, work) = crate::instrumentation::measure_deterministic_work(transition);
            assert_eq!(after.known_value(&at(32)), None);
            assert!(after.has_initialized_bytes_at(&at(32), 4));
            for offset in [0, 36, 64 + 4 * (count - 1)] {
                assert_eq!(after.known_value(&at(offset)), Some(value.clone()));
            }
            let (reference, reference_work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    crate::kernel::reasoning::store_gap::with_store_gap_skip_disabled(transition)
                });
            assert_eq!(after, reference);
            samples.push((work, reference_work));
        }
        assert!(
            samples.iter().all(|(work, _)| *work <= samples[0].0 + 8),
            "{samples:?}"
        );
        assert!(samples[3].1 > samples[0].1 + 128, "{samples:?}");
    }
}

#[test]
fn exact_call_havoc_ignores_disjoint_run_slots_and_holes() {
    let at = |offset: u32| {
        Address::new(
            "local:call-run-havoc".into(),
            AddressOffset::constant(i64::from(offset)),
        )
    };
    let value = crate::kernel::test_terms::int32_literal_value(7);
    let facts = PureFactContext::new();
    for bytes in [1u32, 5] {
        // Write inside the word starting at byte 4. Five bytes also reach
        // the word starting at byte 8.
        let ranges = [crate::kernel::test_terms::int32_width_range(
            at(4),
            1,
            1 + bytes,
            1,
        )];
        let samples = [16, 64, 256, 1024].map(|count| {
            let _session = crate::kernel::VerificationSession::enter();
            let start = at(0);
            let mut before = SymbolicMemory::new()
                .with_block(start.base.clone(), count * 4)
                .seed_fresh_declared_runs(
                    &start,
                    &[ConstantRun {
                        offset: 0,
                        stride: 4,
                        count,
                        value: value.clone(),
                    }],
                );
            for index in (4..count).step_by(2) {
                Arc::make_mut(&mut before.cells).remove(&at(index * 4));
            }
            let transition = || {
                let after =
                    before
                        .clone()
                        .with_call_memory_havoc(Variable(944_021), &ranges, &facts, None);
                assert!(after.matches_call_memory_havoc_result(&before, &ranges, &facts, None));
                after
            };
            let (after, work) = crate::instrumentation::measure_deterministic_work(transition);
            assert_eq!(after.known_value(&at(4)), None);
            assert!(after.has_initialized_bytes_at(&at(4), 4));
            if bytes == 5 {
                assert_eq!(after.known_value(&at(8)), None);
                assert!(after.has_initialized_bytes_at(&at(8), 4));
            } else {
                assert_eq!(after.known_value(&at(8)), Some(value.clone()));
            }
            for offset in [0, 12, (count - 1) * 4] {
                assert_eq!(after.known_value(&at(offset)), Some(value.clone()));
            }
            assert_eq!(after.known_value(&at(16)), None);
            let (reference, reference_work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    crate::kernel::reasoning::store_gap::with_store_gap_skip_disabled(transition)
                });
            assert_eq!(after, reference);
            (work, reference_work)
        });
        assert!(
            samples.iter().all(|(work, _)| *work <= samples[0].0 + 32),
            "{samples:?}"
        );
        assert!(samples[3].1 > samples[0].1 + 128, "{samples:?}");
    }
}

#[test]
fn a_call_over_a_constant_range_does_not_visit_the_elements_of_a_run() {
    // The callee may write elements 2..count - 2 of an `int32` array the
    // caller read before, or all of it; the other elements keep their values.
    let facts = PureFactContext::new();
    let mut samples = Vec::new();
    for count in [256i64, 4_096, 65_536, 1 << 24, 1 << 29] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(944_030));
        let other = Address::symbolic(Variable(944_031));
        let before = SymbolicMemory::new().with_seeded_cells(
            base.clone(),
            4,
            ProgramType::Int32,
            0,
            count as u32,
            intern_memory(SymbolicMemory::new()),
        );
        let range = |base: &Address, start: i64, end: i64| {
            crate::kernel::test_terms::int32_width_range(base.clone(), start as u32, end as u32, 4)
        };
        let live = |memory: &SymbolicMemory| {
            memory.cells.runs().map(CellRun::live_count).sum::<u64>() as i64
        };
        for (case, ranges, kept) in [
            (0, vec![range(&base, 2, count - 2)], 4),
            (1, vec![range(&base, 0, count)], 0),
            // Another written block does not matter once the whole run goes.
            (2, vec![range(&other, 0, 1), range(&base, 0, count)], 0),
        ] {
            let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
                before
                    .clone()
                    .with_call_memory_havoc(Variable(944_032), &ranges, &facts, None)
            });
            assert_eq!(live(&after), kept, "case {case} at {count}");
            for element in [0, 1, count - 2, count - 1] {
                let pointer = base.offset_by_bytes(4 * element as u32);
                assert_eq!(after.known_value(&pointer).is_some(), kept != 0);
            }
            for element in [2, count - 3] {
                let pointer = base.offset_by_bytes(4 * element as u32);
                assert!(after.known_value(&pointer).is_none());
            }
            samples.push((case, count, work));
        }
    }
    for case in 0..3 {
        let works = samples
            .iter()
            .filter(|sample| sample.0 == case)
            .map(|sample| sample.2)
            .collect::<Vec<_>>();
        assert!(
            works.iter().all(|work| *work <= works[0] + 8),
            "a call must not visit the elements it may write: {samples:?}"
        );
    }
}

/// The step over a call that may write two bytes of `p` at `at`, with `i` in
/// `0..last`, beside `size` bytes of `p` and of a viewed `q`.
fn call_at_an_unknown_offset_work(size: u32, at: &str, last: u32) -> usize {
    let c = format!(
        "#include <string.h>\nint f(unsigned char *p, unsigned char *q, int i) {{ memset({at}, 0, 2); return q[1]; }}"
    );
    let click = format!(
        "verifying \"call.c\";
int32 f(uint8* p, uint8* q, int32 i) {{
    owns p[0..{size}];
    views q[0..{size}];
    requires 0 <= i and i < {last};
    ensures result == q[1];
}} by {{ step(); step_until(function.exit); close(); }}"
    );
    let (result, tactics) = crate::instrumentation::collect_tactic_work(|| {
        crate::surface::verify_c_sources(&click, &[("call.c", c.as_str())])
    });
    result.unwrap_or_else(|error| panic!("{size} {at}: {}", error.report()));
    tactics
        .iter()
        .find(|sample| sample.tactic.tactic_name == "step")
        .expect("the call is measured")
        .work
}

/// A call that writes at an unknown offset asks about a run of cells as a
/// whole, then halves it to find the few the write may reach.
#[test]
fn a_call_at_an_unknown_offset_does_not_visit_the_elements_of_a_run() {
    let work = [16, 64, 256, 1024, 4096]
        .map(|size| call_at_an_unknown_offset_work(size, "p + (i + 4)", 3));
    // Four times the elements take two more halvings at each end.
    let step = work[2].saturating_sub(work[1]);
    assert!(step <= work[1] / 4, "{work:?}");
    assert!(
        work.windows(2)
            .skip(2)
            .all(|pair| pair[1] <= pair[0] + 2 * step + 64),
        "{work:?}"
    );
}

/// A write that may land anywhere in a long run drops all of it at once.
#[test]
fn a_call_that_may_write_all_of_a_run_does_not_visit_its_elements() {
    let work = [64, 256, 1024, 4096, 16384]
        .map(|size| call_at_an_unknown_offset_work(size, "p + i", size - 2));
    assert!(
        work.iter().all(|work_at| *work_at <= work[0] + work[0] / 4),
        "{work:?}"
    );
}
