#[test]
fn resource_count_arithmetic_keeps_both_read_versions_without_exporting_words() {
    use crate::kernel::{KernelTermExport, KernelTermNode};
    let mut observations = Vec::new();
    for unrelated in [4, 32, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1_099_860));
        let mut entry = ExecutionState::new();
        for index in 0..unrelated {
            let other = Address::symbolic(Variable(1_100_300 + u64::from(index)));
            let memory = entry
                .memory()
                .clone()
                .store(other, crate::kernel::test_terms::int32_literal_value(index));
            entry = entry.with_memory(memory);
        }
        let memory = entry.memory().clone().store(
            cell.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        );
        let after = entry.clone().with_memory(memory);
        let entry = StoredMachineTerm::read_at(&entry, &cell, MachineIntegerType::Int32);
        let after = StoredMachineTerm::read_at(&after, &cell, MachineIntegerType::Int32);
        assert_ne!(entry.root(), after.root());

        let exports = KernelTermExport::machine_export_count();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let operands = [entry.operand_view(), after.operand_view()];
            for operator in [MachineBinaryOp::Add, MachineBinaryOp::Subtract] {
                let result = combine_resource_count(operator, operands);
                let KernelTermNode::MachineBinary {
                    operator: written,
                    arguments: [left, right],
                    ..
                } = result.node()
                else {
                    panic!("distinct read versions must survive count arithmetic");
                };
                assert_eq!(*written, operator);
                assert_eq!(Some(left), entry.root());
                assert_eq!(Some(right), after.root());
                assert!(!result.has_cached_native_argument());
            }
            let result = combine_resource_count(
                MachineBinaryOp::Subtract,
                [entry.operand_view(), entry.operand_view()],
            );
            assert_eq!(
                MachineOperandView::Shared(&result).written_word32(),
                Some(0)
            );
        });
        assert!(!entry.has_written_output());
        assert!(!after.has_written_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        observations.push(work);
    }
    assert!(
        observations
            .iter()
            .all(|work| *work <= observations[0] + 16),
        "{observations:?}"
    );
}
