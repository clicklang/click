use super::*;
use crate::kernel::test_terms::int32_literal;

#[test]
fn boolean_calls_keep_shared_arguments_across_selected_native_readings() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999410));
        for _ in 0..size {
            operand = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [operand.clone(), operand],
            );
        }
        let application = SharedPureApplication::intern(
            "boolean_shared_argument".into(),
            vec![PureFunctionArgument::from(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, operand.clone())
                    .unwrap(),
            )],
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let root = KernelTermImport::default().boolean_call(&application);
            let KernelTermNode::Call { arguments, .. } = root.node() else {
                panic!();
            };
            assert_eq!(arguments[0], operand);
            for _ in 0..size {
                let native = root.boolean_call_application().unwrap();

                let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(value)) =
                    &native.arguments()[0]
                else {
                    panic!();
                };
                assert_eq!(value.shared_operand(), Some(&operand));
            }
            assert_eq!(
                crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                    &root,
                    Variable(999411),
                    &int32_literal(1)
                ),
                Some(root.clone())
            );
            assert_eq!(
                crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                    &root,
                    Variable(999411),
                    &Address::null()
                ),
                Some(root)
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 200 * size + 2000, "size={size}, work={work}");
    }
}

#[test]
fn nested_boolean_argument_handoffs_retain_linear_shared_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        // Each size starts with a fresh operand, including its descriptor cache.
        let mut root = KernelTerm::variable(KernelType::Bool, Variable(999550 + size as u64));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                let next = KernelTerm::fixture_call(
                    KernelType::Bool,
                    "nested_bool".into(),
                    vec![root.clone(), root.clone()],
                );

                let KernelTermNode::Call { arguments, .. } = next.node() else {
                    panic!()
                };
                assert_eq!(arguments, &[root.clone(), root]);
                root = next;
            }
            let key = root.condition_storage_key();
            assert_eq!(key, root.condition_storage_key());
            let mut prefix = &root;
            while let KernelTermNode::Call { arguments, .. } = prefix.node() {
                assert!(matches!(
                    prefix.0.machine_leaf.0.get(),
                    Some(MachineLeaf::BooleanApplication(_))
                ));
                prefix = &arguments[0];
            }
            let mapped =
                crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                    &root,
                    Variable(999551),
                    &int32_literal(1),
                )
                .unwrap();
            assert_eq!(mapped, root);
            let mapped = crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                &root,
                Variable(999551),
                &Address::null(),
            )
            .unwrap();
            assert_eq!(mapped, root);
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 100 * size + 100, "size={size}, work={work}");
    }
}
