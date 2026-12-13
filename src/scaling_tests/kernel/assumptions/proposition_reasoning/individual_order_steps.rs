use crate::kernel::test_terms::{int32_literal, int32_var, root_condition};
#[test]
fn individual_order_steps_keep_growing_shared_endpoints() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(995211));
        let upper = int32_literal(100);
        let mut facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Multiply,
                    [root.clone(), root.clone()],
                );
                let source = Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::LessThan
                        .condition(observed(root.clone()), IntegerTerm::constant_i64(100)),
                    true,
                );
                facts = facts
                    .assume_condition_field(
                        root_condition::signed_less_equal(
                            int32_literal(0),
                            int32_var(Variable(996000 + index)),
                        ),
                        true,
                    )
                    .assume_proposition(source.clone());
                let step = facts
                    .exact_direct_operand_order_step(
                        MachineOperandView::Shared(&root),
                        MachineOperandView::Shared(&upper),
                        true,
                    )
                    .unwrap();
                assert_eq!(step.premise(), &source);
                assert!(facts.checks_exact_order_step(&step));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1 * 5, "{samples:?}");
    }
}
