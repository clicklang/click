use super::*;

#[test]
fn representation_axiom_has_fixed_work_at_distant_word_addresses() {
    let work = [0, 16, 1024, 1_000_000].map(|offset| {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(8_390_002)).offset_by_bytes(offset);
        let point = ExecutionState::new().program_point();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            prove_uint32_from_le_bytes(Pointer::new(pointer, ProgramType::UInt32Pointer), &point)
        });
        result.expect("representation axiom");
        work
    });
    assert!(work[0] > 0);
    assert!(work.iter().all(|n| *n == work[0]), "{work:?}");
}

#[test]
fn target_fact_lowering_ignores_unrelated_state_and_store_history() {
    let costs = [4, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(8_390_003));
        let mut memory = SymbolicMemory::new();
        for index in 0..size {
            memory = memory.store(
                base.offset_by_bytes(index * 4),
                crate::kernel::test_terms::uint32_value(crate::kernel::test_terms::int32_literal(
                    index,
                )),
            );
        }
        let state = ExecutionState::new().with_memory(memory);
        let proposition = SpecProposition::Predicate {
            resource_state_dependent: false,
            resource_snapshot: None,
            name: LITTLE_ENDIAN_PREDICATE_NAME.into(),
            arguments: vec![],
        };
        let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::program_lower_spec_proposition_at_state(
                &state,
                &proposition,
                Some(&state),
                &PureFactContext::new(),
            )
        });
        let (fact, _, _) = lowered.unwrap();
        assert_eq!(fact, ExecutionEnvironment::new().byte_order_fact());
        assert_ne!(
            fact,
            ExecutionEnvironment::new()
                .with_byte_order(ByteOrder::Big)
                .byte_order_fact()
        );
        work
    });
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}
