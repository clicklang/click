use crate::kernel::test_terms::{
    int32_literal, int32_var, integer_observation, read_word, root_condition,
};
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn memory_order_queries_scale_across_growing_prefixes_and_fact_contexts() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(993211));
        let target = integer_observation(format, int32_var(Variable(993212))).unwrap();
        let mut facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                facts = facts.assume_condition_field(
                    root_condition::signed_less_equal(
                        0u32.into(),
                        int32_var(Variable(994000 + index)),
                    ),
                    true,
                );
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Multiply,
                    [root.clone(), root.clone()],
                );
                let query = crate::kernel::IntegerComparisonOperator::LessThan.condition(
                    IntegerTerm::Machine(
                        SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap(),
                    ),
                    target.clone(),
                );
                assert!(!facts.proves_stored_order_condition_for_memory_resolution(&query, true));
                let child = facts.clone().assume_condition_field(query.clone(), true);
                assert!(
                    child.proves_stored_order_condition_for_memory_resolution(&query, true),
                    "size {size}, prefix {index}: exact {:?}, graph {}",
                    child.exact_written_condition_value(&query),
                    child.difference_graph_proves_stored(&query)
                );
                assert!(!facts.proves_stored_order_condition_for_memory_resolution(&query, true));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1 * 5, "{samples:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn shared_read_order_bucket_ignores_unrelated_addresses() {
    let mut samples = Vec::new();
    for unrelated in [0usize, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(993_221));
        let mut context = PureFactContext::new();
        for index in 0..(unrelated + 8) {
            let address = if index < 8 {
                pointer.clone()
            } else {
                Address::symbolic(Variable(993_300 + index as u64))
            };
            let memory = crate::kernel::intern_memory(
                SymbolicMemory::new().with_block(format!("order-retained_state-{index}"), 0),
            );
            let read = read_word(
                ProgramPoint::at(&memory),
                Box::new(address),
                LoadKind::Int32,
            );
            let shared = KernelTermImport::default()
                .machine_arithmetic(MachineIntegerType::Int32, &read)
                .unwrap();
            let upper = int32_literal(20);
            let condition = crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [
                    MachineOperandView::Shared(&shared),
                    MachineOperandView::Old(&upper),
                ],
            );
            context = context.assume_condition_field(condition, true);
        }
        let (count, work) = crate::instrumentation::measure_deterministic_work(|| {
            context
                .order_facts_by_lower
                .loads_of(&pointer, LoadKind::Int32)
                .count()
        });
        assert_eq!(count, 8);
        samples.push(work);
    }
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}
