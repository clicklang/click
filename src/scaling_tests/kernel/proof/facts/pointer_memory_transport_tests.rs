use super::*;
#[test]
fn full_pointer_fact_transport_checks_provenance_and_the_whole_read() {
    let _session = VerificationSession::enter();
    let cell = Address::new(
        "pointer-retained_state-cell".into(),
        AddressOffset::constant(0),
    );
    let start = crate::kernel::ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(cell.base.clone(), 8));
    let declared = start
        .clone()
        .with_memory(start.memory().clone().with_block("other-local", 4));
    let before = start.program_point();
    let after = declared.program_point();
    let pointer = |point: &crate::kernel::ProgramPoint| {
        Pointer::from_read(
            Address::loaded_value_at(point, &cell),
            ProgramType::Int32Pointer,
            &point.seen_memory(),
            &cell,
        )
    };
    let rhs = Pointer::new(
        Address::symbolic(Variable(991_100)),
        ProgramType::Int32Pointer,
    );
    let fact = |pointer| {
        Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&pointer, &rhs.clone()),
            true,
        )
    };
    let source = fact(pointer(&before));
    let target = fact(pointer(&after));
    let origin = Address::symbolic(Variable(991_101));
    let forged = fact(
        pointer(&after)
            .with_provenance(origin.clone())
            .with_bounds_owner(Some(origin)),
    );
    let overwritten = declared
        .clone()
        .with_memory(declared.memory().clone().store(
            cell.clone().offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        ))
        .program_point();
    let wrong_state = fact(pointer(&overwritten));
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let mut facts = PureFactStore::from_ordered(std::slice::from_ref(&source));
        for index in 0..size {
            facts = facts.with_fact(Proposition::condition_is(
                crate::kernel::test_terms::root_condition::int32_equal(
                    crate::kernel::test_terms::int32_var(Variable(992_100 + index)),
                    crate::kernel::test_terms::int32_literal(7),
                ),
                true,
            ));
        }
        for index in 0..size {
            // TODO(M5-delete): needs root API `SubobjectBounds::new` over a root.
            let width = crate::kernel::test_terms::stored(
                crate::kernel::test_terms::int32_literal(u32::try_from(index + 1).unwrap()),
            );
            let selected = pointer(&before).with_bounds(Some(SubobjectBounds::new(
                cell.clone(),
                crate::kernel::MachineOperandView::Shared(&width),
            )));
            facts = facts.with_fact(Proposition::condition_is(
                StoredConditionTerm::written_pointer_equal(&selected.clone(), &selected),
                true,
            ));
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(facts.matching_fact_across_effects(&target, &[]).is_some());
            assert!(facts.matching_fact_across_effects(&forged, &[]).is_none());
            assert!(
                facts
                    .matching_fact_across_effects(&wrong_state, &[])
                    .is_none()
            );
        });
        samples.push(work);
    }
    eprintln!("full-pointer transport work: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}
