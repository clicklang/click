// Scaling tests of `src/kernel/tests/scalar_array_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn compact_scalar_arrays_copy_uniform_values_without_expanding_storage_or_work() {
    let mut samples = Vec::new();
    for count in [8, 1024, 1_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let (memory, work) = crate::instrumentation::measure_deterministic_work(|| {
            seeded(count)
                .initialize_scalar_array(
                    &pointer("local:array-target", 0),
                    ProgramType::UInt32,
                    count,
                    ProgramValue::pointer(pointer("local:array-source", 0)),
                    true,
                )
                .unwrap()
        });
        assert_eq!(memory.cells.concrete().len(), 0);
        assert_eq!(
            memory
                .cells
                .runs_in_block(&"local:array-source".into())
                .count(),
            1
        );
        assert_eq!(
            memory
                .cells
                .runs_in_block(&"local:array-target".into())
                .count(),
            1
        );
        assert_eq!(
            memory.load(&pointer("local:array-target", i64::from(count - 1) * 4)),
            ExpressionOutcome::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(Variable(
                    912_345
                )))
            ))
        );
        assert!(memory.has_initialized_bytes_at(&pointer("local:array-target", 0), count * 4));
        let mutated = memory.clone().store(
            pointer("local:array-source", 0),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                99u32.into(),
            )),
        );
        assert_eq!(
            mutated.load(&pointer("local:array-target", 0)),
            memory.load(&pointer("local:array-target", 0))
        );
        samples.push((count, work));
    }
    eprintln!("uniform array initialization/copy (length, work): {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 32),
        "{samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn scalar_array_copy_after_call_captures_unknown_initialized_values_compactly() {
    let mut samples = Vec::new();
    for count in [8, 1024, 1_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = pointer("local:array-source", 0);
        let target = pointer("local:array-target", 0);
        let written = MemoryRange::new_with_element_width(
            source.clone(),
            crate::kernel::MachineOperandView::Old(&0u32.into()),
            crate::kernel::MachineOperandView::Old(&(count * 4).into()),
            1,
        );
        let after_call = seeded(count).with_call_memory_havoc(
            Variable(912_347),
            &[written],
            &PureFactContext::new(),
            None,
        );
        assert!(after_call.has_initialized_bytes_at(&source, count * 4));
        assert_eq!(after_call.cells.runs_in_block(&source.base).count(), 0);
        let retained_state = intern_memory_ref(&after_call);
        let (copied, work) = crate::instrumentation::measure_deterministic_work(|| {
            after_call
                .initialize_scalar_array(
                    &target,
                    ProgramType::UInt32,
                    count,
                    ProgramValue::pointer(source.clone()),
                    true,
                )
                .unwrap()
        });
        let run = copied.cells.runs_in_block(&target.base).next().unwrap();
        assert_eq!(run.source().as_ref(), Some(&retained_state));
        assert!(
            matches!(run.value_mode(), crate::kernel::primitives::RunValueMode::Copy {
            source_base
        } if source_base == &source)
        );
        assert_eq!(copied.cells.runs_in_block(&target.base).count(), 1);
        assert_eq!(copied.cells.concrete().len(), 0);
        for index in [0, count - 1] {
            let at = pointer("local:array-target", i64::from(index) * 4);
            let held = copied.load(&at);
            assert!(matches!(
                held,
                ExpressionOutcome::Value(ProgramValue::UInt32(_))
            ));
            assert_ne!(
                held,
                ExpressionOutcome::Value(crate::kernel::uint32(
                    crate::kernel::StoredMachineTerm::variable(
                        crate::kernel::MachineIntegerType::UInt32,
                        Variable(912_345)
                    )
                ))
            );
            let changed = copied.clone().store(
                pointer("local:array-source", i64::from(index) * 4),
                crate::kernel::uint32(99u32),
            );
            assert_eq!(changed.load(&at), held);
        }
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 32),
        "{samples:?}"
    );
}

#[test]
fn compact_array_regions_copy_and_overwrite_preserve_neighbors_and_scale() {
    let mut samples = Vec::new();
    for count in [4, 1024, 1_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let bytes = count * 4;
        let source = pointer("local:region-source", 4);
        let target = pointer("local:region-target", 4);
        let context = PureFactContext::new();
        let (memory, work) = crate::instrumentation::measure_deterministic_work(|| {
            let memory = SymbolicMemory::new()
                .with_block(source.base.clone(), bytes + 8)
                .with_block(target.base.clone(), bytes + 8)
                .store(
                    pointer("local:region-target", 0),
                    ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                        11u32.into(),
                    )),
                )
                .store(
                    pointer("local:region-target", i64::from(bytes) + 4),
                    ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                        17u32.into(),
                    )),
                )
                .write_scalar_array_region(
                    &source,
                    ProgramType::UInt32,
                    count,
                    ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                        7u32.into(),
                    )),
                    false,
                    false,
                    &context,
                )
                .unwrap()
                .write_scalar_array_region(
                    &target,
                    ProgramType::UInt32,
                    count,
                    ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                        99u32.into(),
                    )),
                    false,
                    false,
                    &context,
                )
                .unwrap();
            memory
                .write_scalar_array_region(
                    &target,
                    ProgramType::UInt32,
                    count,
                    ProgramValue::pointer(source.clone()),
                    true,
                    false,
                    &context,
                )
                .unwrap()
        });
        for (offset, value) in [
            (0, 11),
            (4, 7),
            (i64::from(bytes), 7),
            (i64::from(bytes) + 4, 17),
        ] {
            assert_eq!(
                memory.load(&pointer("local:region-target", offset)),
                ExpressionOutcome::Value(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::from_written_word(value.into())
                ))
            );
        }
        assert_eq!(memory.cells.concrete().len(), 2);
        assert_eq!(memory.cells.runs_in_block(&target.base).count(), 1);
        assert!(memory.has_initialized_bytes_at(&target, bytes));
        let mutated = memory.store(
            source,
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                101u32.into(),
            )),
        );
        assert_eq!(
            mutated.load(&target),
            ExpressionOutcome::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(7u32.into())
            ))
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn scalar_array_states_preserve_sparse_lanes_without_length_work() {
    let mut samples = Vec::new();
    for count in [8, 1024, 1_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = pointer("local:array-source", 0);
        let target = pointer("local:array-target", 0);
        let lane = ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            OldMachineTerm::var(Variable(912_346)),
        ));
        let memory = seeded(count).store(source.clone(), lane.clone()).store(
            pointer("local:array-source", i64::from(count - 1) * 4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                17u32.into(),
            )),
        );
        let (copied, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory
                .initialize_scalar_array(
                    &target,
                    ProgramType::UInt32,
                    count,
                    ProgramValue::pointer(source.clone()),
                    true,
                )
                .unwrap()
        });
        assert_eq!(copied.cells.concrete().len(), 4);
        assert_eq!(copied.cells.runs_in_block(&target.base).count(), 1);
        assert_eq!(copied.load(&target), ExpressionOutcome::Value(lane.clone()));
        assert_eq!(
            copied.load(&pointer("local:array-target", i64::from(count - 1) * 4)),
            ExpressionOutcome::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(17u32.into())
            ))
        );
        let changed = copied
            .store(
                source.clone(),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    99u32.into(),
                )),
            )
            .store(
                pointer("local:array-target", 4),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    18u32.into(),
                )),
            );
        assert_eq!(changed.load(&target), ExpressionOutcome::Value(lane));
        assert_eq!(
            changed.load(&pointer("local:array-source", 4)),
            ExpressionOutcome::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(Variable(
                    912_345
                )))
            ))
        );
        samples.push((count, work));
    }
    eprintln!("sparse state copy (length, work): {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 32),
        "{samples:?}"
    );
}

#[test]
fn scalar_array_state_region_does_not_scan_unrelated_sibling_cells() {
    let mut samples = Vec::new();
    for siblings in [1, 64, 2048] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = pointer("local:siblings", 4);
        let target = pointer("local:target", 0);
        let mut memory = SymbolicMemory::new()
            .with_block(source.base.clone(), (siblings + 5) * 4)
            .with_block(target.base.clone(), 16)
            .write_scalar_array_region(
                &source,
                ProgramType::UInt32,
                4,
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    7u32.into(),
                )),
                false,
                false,
                &PureFactContext::new(),
            )
            .unwrap()
            .store(
                source.clone(),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    9u32.into(),
                )),
            );
        for index in 0..siblings {
            memory = memory.store(
                pointer("local:siblings", i64::from(index + 5) * 4),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    11u32.into(),
                )),
            );
        }
        // The copy reads its source where it runs, a point held before it.
        let site = ProgramPoint::starting_at(&memory);
        let (copied, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory
                .write_scalar_array_region_at(
                    &target,
                    ProgramType::UInt32,
                    4,
                    ProgramValue::pointer(source),
                    true,
                    false,
                    &PureFactContext::new(),
                    Some(&site),
                )
                .unwrap()
        });
        assert_eq!(
            copied.load(&target),
            ExpressionOutcome::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(9u32.into())
            ))
        );
        samples.push((siblings, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 128),
        "{samples:?}"
    );
}

#[test]
fn scalar_array_write_borrow_requirement_ignores_alias_and_borrow_counts() {
    use crate::kernel::borrows::BorrowLedger;

    let _session = crate::kernel::VerificationSession::enter();
    let state = scalar_array_region_state();
    let source = pointer("local:array-source", 0);
    for grow_aliases in [true, false] {
        let mut samples = [Vec::new(), Vec::new()];
        for count in [4, 16, 64] {
            let mut assumptions = PureFactContext::new();
            if grow_aliases {
                for i in 0..count {
                    assumptions = assumptions.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &source.clone(),
                            &Address::symbolic(Variable(913_000 + i)),
                        ),
                        true,
                    );
                }
            }
            let mut ledger = BorrowLedger::new();
            let lender = ledger.fresh_participant().unwrap();
            let reader = ledger.fresh_participant().unwrap();
            for i in 0..if grow_aliases { 1 } else { count } {
                let backing =
                    ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                        Address::symbolic(Variable(914_000 + i)),
                        0,
                        1,
                    ));
                let occurrence = ResourceContext::new()
                    .unchecked_with_fact(backing.clone())
                    .unique_owned_occurrence_for_fact(&backing)
                    .unwrap()
                    .0;
                let opening = ledger.lend(lender, reader, occurrence, backing).unwrap();
                ledger = ledger.apply(&opening.transition).unwrap();
            }
            let state = state.clone().with_borrow_ledger(Some(ledger));
            for (copy, samples) in [true, false].into_iter().zip(&mut samples) {
                let (write, work) = crate::instrumentation::measure_deterministic_work(|| {
                    execute_test_scalar_array_write(&state, 4, copy, &assumptions)
                });
                assert!(matches!(write.outcome, StatementOutcome::Normal(_)));
                let [obligation] = write.obligations.as_slice() else {
                    panic!("expected one borrow separation obligation");
                };
                assert!(matches!(
                    obligation.proposition(),
                    Proposition::ResourceSeparate { .. }
                ));
                samples.push(work);
            }
        }
        for samples in samples {
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 32),
                "{grow_aliases}: {samples:?}"
            );
        }
    }
}

#[test]
fn local_scalar_array_tail_fill_replaces_values_independent_of_length_and_other_blocks() {
    let format = MachineIntegerType::Int16;
    let short = |bits| {
        let constant = MachineIntegerConstant::from_bits(format.format(), bits).unwrap();
        ProgramValue::Int16(crate::kernel::RetainedInt16::from_written_word(
            format.constant_term(constant).unwrap(),
        ))
    };
    let samples = [(4, 0), (1024, 64), (1_000_000, 1024)].map(|(count, unrelated)| {
        let _session = crate::kernel::VerificationSession::enter();
        let prefix = pointer("local:tail", 0);
        let start = prefix.offset_by_bytes(2);
        let last = prefix.offset_by_bytes(2 * count);
        let mut memory = SymbolicMemory::new()
            .with_block(prefix.base.clone(), 2 * (count + 1))
            .store(prefix.clone(), short(42))
            .store(last.clone(), short(7));
        for index in 0..unrelated {
            memory =
                memory.with_uninitialized_object(pointer(&format!("local:other-{index}"), 0), 2);
        }
        let (memory, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory
                .write_scalar_array_region(
                    &start,
                    ProgramType::Int16,
                    count,
                    short(0),
                    false,
                    false,
                    &PureFactContext::new(),
                )
                .unwrap()
        });
        assert_eq!(memory.load(&prefix), ExpressionOutcome::Value(short(42)));
        assert_eq!(memory.load(&last), ExpressionOutcome::Value(short(0)));
        assert_eq!(memory.cells.runs_in_block(&prefix.base).count(), 1);
        work
    });
    eprintln!("local scalar array tail fill (small, medium, large): {samples:?}");
    assert!(samples.iter().all(|work| *work <= samples[0] + 32));
}
