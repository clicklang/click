// Deterministic work for the selected bounded pointer-value query.
use super::*;
use crate::kernel::MachineCastSpelling;

#[test]
fn bounded_pointer_value_skips_unrelated_facts_cells_and_history() {
    let mut samples = Vec::new();
    let mut wide_samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(128));
        let possible_write = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(9_880_301), 4),
        );
        let stored = Address::symbolic(Variable(9_880_302));
        let mut memory = SymbolicMemory::new();
        let mut context = PureFactContext::new();
        for index in 0..size {
            let block = format!("local:irrelevant-{index}");
            memory = memory.with_block(block.clone(), 4).store(
                Address::new(AddressBase::Concrete(block), AddressOffset::constant(0)),
                crate::kernel::test_terms::int32_literal_value(1),
            );
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(9_881_000 + 2 * index)),
                    &Address::symbolic(Variable(9_881_001 + 2 * index)),
                ),
                true,
            );
        }
        memory = memory.store(
            field.clone(),
            ProgramValue::typed_pointer(stored.clone(), ProgramType::Int32Pointer),
        );
        // The read is made at a point on a path, where the touch index names
        // the step that last changed its cell; the cache forgetting is a step
        // of its own.
        let written = crate::kernel::ExecutionState::new().with_memory(memory);
        memory = written.memory().clone().without_possible_aliasing_cells(
            &possible_write,
            4,
            &PureFactContext::new(),
        );
        let forgotten = written.with_memory(memory);
        let point = forgotten.program_point();
        let read = Address::loaded_value_at(&point, &field);
        let (holds, work) = crate::instrumentation::measure_deterministic_work(|| {
            pointer_read_has_recorded_value(&read, &stored, &context)
        });
        assert!(holds);
        assert!(work > 0);
        samples.push(work);
        let wide_address = field.offset_by_bytes(32);
        let write_alias = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(9_880_303), 4),
        );
        context = context.assume_condition_field(
            StoredConditionTerm::address_equal(&write_alias.clone(), &wide_address.clone()),
            true,
        );
        let parent = Address::symbolic(Variable(9_880_304));
        let parent_alias = Address::symbolic(Variable(9_880_305));
        context = context.assume_condition_field(
            StoredConditionTerm::address_equal(&parent.clone(), &parent_alias.clone()),
            true,
        );
        let value = OldMachineTerm::IntegerAddress(
            Box::new(parent),
            crate::kernel::AddressObjectClass::NONE,
        );
        let wanted = OldMachineTerm::IntegerAddress(
            Box::new(parent_alias),
            crate::kernel::AddressObjectClass::NONE,
        );
        let source = forgotten
            .clone()
            .with_memory(forgotten.memory().clone().store(
                write_alias,
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(value.clone())),
            ));
        let wide_read = OldMachineTerm::read_named(
            source.program_point(),
            Box::new(wide_address),
            LoadKind::Bits64,
        );
        let (holds, work) = crate::instrumentation::measure_deterministic_work(|| {
            wide_read_has_recorded_value(&wide_read, &wanted, &context)
        });
        assert!(holds);
        assert!(work > 0);
        wide_samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
    assert!(
        wide_samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{wide_samples:?}"
    );
}

#[test]
fn complete_read_domains_use_numeric_storage_classes_without_scanning_other_classes() {
    let costs = [4u64, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut facts = PureFactContext::new();
        let equal = |a: Address, b: Address| {
            StoredConditionTerm::uint64_equal(
                OldMachineTerm::integer_address(a),
                OldMachineTerm::integer_address(b),
            )
        };
        for index in 0..size {
            facts = facts.assume_condition_field(
                equal(
                    Address::symbolic(Variable(9_890_000 + index * 2)),
                    Address::symbolic(Variable(9_890_001 + index * 2)),
                ),
                true,
            );
        }
        let a = Address::symbolic(Variable(9_889_000));
        let b = Address::symbolic(Variable(9_889_001));
        facts = facts.assume_condition_field(equal(a.clone(), b.clone()), true);
        let memory = intern_memory(SymbolicMemory::new());
        let left = Address::loaded_value(&memory, &a);
        let right = Address::loaded_value(&memory, &b);
        let (holds, work) = crate::instrumentation::measure_deterministic_work(|| {
            pointer_read_provenance_equal(&left, &right, &facts)
                && pointer_read_bounds_equal(&left, &right, &facts)
        });
        assert!(holds);
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 128),
        "{costs:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn copied_pointer_frames_ignore_unrelated_separations() {
    let costs = [16u64, 64, 256, 1024].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let _reads = crate::kernel::TransportReadScope::enter();
        let separation = |a: Address, a_words: u32, b: Address| Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(
                crate::kernel::test_terms::int32_literal_range(a, 0, a_words),
            )),
            right: Box::new(Resource::Memory(
                crate::kernel::test_terms::int32_literal_range(b, 0, 8),
            )),
        };
        let mut facts = PureFactContext::new();
        for index in 0..size {
            facts = facts.assume_proposition(separation(
                Address::symbolic(Variable(9_910_000 + index * 2)),
                4,
                Address::symbolic(Variable(9_910_001 + index * 2)),
            ));
        }
        let header = Address::symbolic(Variable(9_909_000));
        let field = header.clone().offset_by_bytes(8);
        let buffer = Address::symbolic(Variable(9_909_001));
        let target = Address::symbolic(Variable(9_909_002));
        let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer).with_bounds(Some(
            SubobjectBounds::new(target, crate::kernel::MachineOperandView::Old(&4u32.into())),
        ));
        let before =
            SymbolicMemory::new().store(field.clone(), ProgramValue::Pointer(stored.clone()));
        let write = buffer.clone().offset_by_bytes(4);
        let after = before
            .clone()
            .without_possible_aliasing_cells(&write, 4, &PureFactContext::new())
            .store(write.clone(), crate::kernel::int32(7u32));
        facts = facts.assume_proposition(separation(header, 4, buffer));
        let (holds, work) = crate::instrumentation::measure_deterministic_work(|| {
            let (read, equality) =
                explicit_pointer_store_frame(&before, &after, &field, &write, &facts).unwrap();
            let derived = facts.clone().assume_proposition(equality);
            derived.pointer_provenance_match(&read, &stored)
        });
        assert!(holds);
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 128),
        "{costs:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.6s in the parallel gate"]
fn packed_word_transport_visits_only_the_selected_word_and_delta() {
    let samples = [4u32, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new("packed-scaling".into(), AddressOffset::constant(0));
        let mut memory = SymbolicMemory::new().with_block("packed-scaling", 32);
        let mut context = PureFactContext::new();
        for index in 0..size {
            let name = format!("local:unrelated-packed-{index}");
            memory = memory.with_block(name.clone(), 4).store(
                Address::new(name.into(), AddressOffset::constant(0)),
                crate::kernel::test_terms::int32_literal_value(index),
            );
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(9_892_000 + 2 * u64::from(index))),
                    &Address::symbolic(Variable(9_892_001 + 2 * u64::from(index))),
                ),
                true,
            );
        }
        let state = crate::kernel::ExecutionState::new().with_memory(memory);
        let before = intern_memory(state.memory().clone());
        let bits = OldMachineTerm::read_named(
            state.program_point(),
            Box::new(field.clone()),
            LoadKind::Bits64,
        );
        let value = Pointer::from_read(
            Address::from_integer_address(crate::kernel::MachineOperandView::Old(&bits))
                .expect("test value reconstructs a numeric address"),
            ProgramType::VoidPointer,
            &before,
            &field,
        );
        let parent = Pointer::new(
            Address::symbolic(Variable(9_891_000)),
            ProgramType::VoidPointer,
        );
        let source = Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&value, &parent),
            true,
        );
        context = context.assume_proposition(source.clone());
        let one_write = state.clone().with_memory(state.memory().clone().store(
            field.clone().offset_by_bytes(24),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        let (one_theorem, unrelated_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                let selected = OldMachineTerm::read_named(
                    one_write.program_point(),
                    Box::new(field.clone()),
                    LoadKind::Bits64,
                );
                assert_eq!(selected, bits, "a disjoint word keeps the read version");
                prove_program_condition_fact_transport(
                    &source,
                    &one_write.program_point(),
                    &context,
                )
            });
        assert!(
            one_theorem.is_none(),
            "an unchanged read needs no transport"
        );
        assert!(unrelated_work > 0);
        let changed = state.clone().with_memory(state.memory().clone().store(
            field.clone(),
            crate::kernel::test_terms::int32_literal_value(2),
        ));
        let changed_word = OldMachineTerm::read_named(
            changed.program_point(),
            Box::new(field.clone()),
            LoadKind::Bits64,
        );
        assert_ne!(
            changed_word, bits,
            "an overlapping write changes the version"
        );
        // Each disjoint write retains the selected word's version. A query
        // naming only the two endpoints must not search the older stores.
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut after = state;
            for index in 0..size {
                after = after.clone().with_memory(after.memory().clone().store(
                    field.offset_by_bytes(24),
                    crate::kernel::test_terms::int32_literal_value(index),
                ));
                let selected = OldMachineTerm::read_named(
                    after.program_point(),
                    Box::new(field.clone()),
                    LoadKind::Bits64,
                );
                assert_eq!(selected, bits, "step {index} changed the selected word");
                assert!(
                    prove_program_condition_fact_transport(
                        &source,
                        &after.program_point(),
                        &context
                    )
                    .is_none(),
                    "an unchanged read needs no transport"
                );
            }
            after
        });
        assert!(
            prove_program_condition_fact_transport(&source, &after.program_point(), &context)
                .is_none(),
            "a cold endpoint query must not search the older stores"
        );
        assert!(work > 0);
        (unrelated_work, work)
    });
    assert!(
        samples
            .iter()
            .all(|(unrelated, _)| *unrelated <= samples[0].0 + 128),
        "unrelated state must not increase selected query work: {samples:?}"
    );
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 5,
            "selected history must scale near-linearly: {samples:?}"
        );
    }
}

#[test]
fn converted_narrow_read_value_uses_only_selected_terms_and_cells() {
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(9_889_000));
        let mut memory = SymbolicMemory::new();
        let mut facts = PureFactContext::new();
        for index in 0..size {
            memory = memory.store(
                Address::symbolic(Variable(9_890_000 + index)),
                crate::kernel::uint8(7),
            );
            facts = facts.assume_condition_field(
                crate::kernel::test_terms::root_condition::int32_equal(
                    crate::kernel::test_terms::int32_var(Variable(9_891_000 + index)),
                    crate::kernel::test_terms::int32_literal(3),
                ),
                true,
            );
        }
        let value = OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 129);
        memory = memory.store(
            pointer.clone(),
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                value.clone(),
            )),
        );
        let load = OldMachineTerm::read_named(
            crate::kernel::ExecutionState::new()
                .with_memory(memory)
                .program_point(),
            Box::new(pointer),
            LoadKind::UInt8,
        );
        let cast = |value| OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::UInt8,
            to: MachineIntegerType::Int8,
            value: Box::new(value),
        };
        let left = cast(load.clone());
        let right = cast(value.clone());
        let (holds, work) = crate::instrumentation::measure_deterministic_work(|| {
            narrow_read_has_recorded_value(&left, &right, &facts)
        });
        assert!(holds);
        assert!(work > 0);
        samples.push(work);
        assert!(!narrow_read_has_recorded_value(
            &left,
            &cast(OldMachineTerm::narrow_constant(
                MachineIntegerType::UInt8,
                7
            )),
            &facts
        ));
        let other_cast = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::UInt8,
            to: MachineIntegerType::UInt16,
            value: Box::new(value),
        };
        assert!(!narrow_read_has_recorded_value(&left, &other_cast, &facts));
        let OldMachineTerm::MemoryLoad(memory, pointer, _) = load else {
            unreachable!()
        };
        let wide = cast(OldMachineTerm::MemoryLoad(memory, pointer, LoadKind::Int32));
        assert!(!narrow_read_has_recorded_value(&wide, &right, &facts));
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn complete_word_frame_refusal_ignores_the_number_of_observations() {
    let costs = [4u32, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(9_950_001));
        let write = Address::symbolic(Variable(9_950_002));
        let base = intern_memory(SymbolicMemory::new());
        let mut observed = base.memory().clone();
        for index in 0..size {
            observed = observed.materialize_cell_from_source(
                field.offset_by_bytes(index * 8),
                ProgramType::UInt64,
                base.clone(),
            );
        }
        let before = intern_memory(observed);
        // This is the actual read producer, not a warm-up of the query:
        // its provenance names the pre-observation version of the word.
        let value = Pointer::from_read(
            Address::from_integer_address(crate::kernel::MachineOperandView::Old(
                &OldMachineTerm::uint64_constant(8),
            ))
            .expect("test value reconstructs a numeric address"),
            ProgramType::Int32Pointer,
            &before,
            &field,
        );
        let range = |p| {
            Resource::Memory(MemoryRange::new_with_element_width(
                p,
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&1u32.into()),
                8,
            ))
        };
        let context = PureFactContext::new().assume_proposition(Proposition::ResourceSeparate {
            left: Box::new(range(write)),
            right: Box::new(range(field.clone())),
        });
        let overwritten = intern_memory(before.memory().clone().store(
            field.offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        ));
        let changed = Address::loaded_value(&overwritten, &field);
        let (refused, work) = crate::instrumentation::measure_deterministic_work(|| {
            !complete_pointer_reads_equal_across_frame(value.provenance(), &changed, &context)
        });
        assert!(refused, "observation count {size}");
        work
    });
    assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
}
