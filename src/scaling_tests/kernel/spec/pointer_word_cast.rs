use super::*;

#[test]
fn checked_pointer_word_cast_uses_only_the_selected_store_and_alias() {
    let mut observations = Vec::new();
    for unrelated in [4, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let written = Address::symbolic(Variable(1_099_840));
        let selected = Address::symbolic(Variable(1_099_841));
        let target = Address::symbolic(Variable(1_099_842));
        let pointer = Pointer::new(target.clone(), ProgramType::UInt64Pointer)
            .with_bounds(Some(SubobjectBounds::constant(target.clone(), 24)));
        let mut memory = SymbolicMemory::new();
        let mut assumptions = PureFactContext::new();
        for index in 0..unrelated {
            let name = format!("global:unrelated-checked-word-{index}");
            let cell = Address::new(name.into(), AddressOffset::constant(0));
            memory = memory.store(
                cell,
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                    index.into(),
                )),
            );
            assumptions = assumptions.assume_proposition(Proposition::condition_is(
                crate::kernel::test_terms::root_condition::int32_equal(
                    crate::kernel::test_terms::int32_var(Variable(1_100_000 + u64::from(index))),
                    crate::kernel::test_terms::int32_literal(index),
                ),
                true,
            ));
        }
        memory = memory.store(
            written.clone(),
            ProgramValue::PointerInteger(PointerIntegerValue {
                numeric: Box::new(ProgramValue::UInt64(
                    crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::integer_address(
                        target,
                    )),
                )),
                pointer: Box::new(pointer.clone()),
                kind: PointerIntegerKind::Exact,
            }),
        );
        let point = ProgramPoint::of_memory(&memory);
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let word = OldMachineTerm::read_named(point.clone(), selected.clone(), kind);
        let cast = Pointer::from_read_at(
            Address::from_integer_address(crate::kernel::MachineOperandView::Old(&word))
                .expect("test value reconstructs a numeric address"),
            ProgramType::UInt64Pointer,
            &point,
            &selected,
        );
        let (absent, miss_work) = crate::instrumentation::measure_deterministic_work(|| {
            checked_value(&cast, &assumptions)
        });
        assert!(absent.is_none());
        let assumptions = assumptions.assume_proposition(Proposition::condition_is(
            StoredConditionTerm::address_equal(&written, &selected),
            true,
        ));
        let (actual, hit_work) = crate::instrumentation::measure_deterministic_work(|| {
            checked_value(&cast, &assumptions)
        });
        assert_eq!(actual, Some(pointer));
        observations.push((miss_work, hit_work));
    }
    let (miss, hit) = observations[0];
    assert!(
        observations
            .iter()
            .all(|&(miss_work, hit_work)| miss_work <= miss + 16 && hit_work <= hit + 16),
        "{observations:?}"
    );
}
