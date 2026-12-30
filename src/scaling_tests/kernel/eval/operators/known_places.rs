/// A pointer the facts equate with one into a local is placed there by one
/// lookup, for its use and for a step from it, however many pointers equal it,
/// locals ended or are live, or other equalities are known.
#[test]
fn a_pointer_known_equal_to_a_local_is_placed_without_visiting_others() {
    let local = |index: u64| SymbolicMemory::local_pointer(format!("place_{index}").as_str());
    for grow in ["aliases", "ended", "live", "facts"] {
        for ended in [true, false] {
            let samples = [8u64, 32, 128].map(|size| {
                let _session = crate::kernel::VerificationSession::enter();
                let equal = |facts: PureFactContext, left: &Address, right: &Address| {
                    facts.assume_condition_field(
                        StoredConditionTerm::address_equal(left, right),
                        true,
                    )
                };
                let returned = Address::symbolic(Variable(998_000));
                let mut facts = equal(PureFactContext::new(), &returned, &local(0));
                let mut memory = SymbolicMemory::new().with_block(local(0).base.clone(), 8u32);
                for index in 1..=size {
                    let other = Address::symbolic(Variable(998_000 + index));
                    match grow {
                        "aliases" => facts = equal(facts, &other, &returned),
                        "facts" => {
                            let to = Address::symbolic(Variable(998_500 + index));
                            facts = equal(facts, &other, &to);
                        }
                        _ => {
                            memory = memory.with_block(local(index).base.clone(), 8u32);
                            if grow == "ended" {
                                memory = memory.without_local_block(&local(index).base);
                            }
                        }
                    }
                }
                if ended {
                    memory = memory.without_local_block(&local(0).base);
                }
                let state = ExecutionState::new().with_memory(memory);
                let pointer =
                    ProgramValue::typed_pointer(returned.clone(), ProgramType::Int32.ptr());
                let (stale, use_work) = crate::instrumentation::measure_deterministic_work(|| {
                    super::super::expression::freed_pointer_use(&state, &pointer, &facts)
                });
                assert_eq!(stale.is_some(), ended, "{grow}, size={size}");
                let stepped = returned
                    .offset_by_int32_elements(MachineOperandView::Shared(&int32_literal(3)));
                let (place, step_work) = crate::instrumentation::measure_deterministic_work(|| {
                    known_place_in_a_sized_block(&state, &stepped, &facts)
                });
                let past = local(0)
                    .offset_by_int32_elements(MachineOperandView::Shared(&int32_literal(3)));
                assert_eq!(place, (!ended).then_some(past), "{grow}, size={size}");
                [use_work, step_work]
            });
            for kind in 0..2 {
                assert!(
                    samples
                        .iter()
                        .all(|work| work[kind] <= samples[0][kind] + 64),
                    "{grow}, ended={ended}: {samples:?}"
                );
            }
        }
    }
}
