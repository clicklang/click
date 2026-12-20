#[test]
fn shared_checking_simplification_visits_dag_nodes_once() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = KernelTerm::variable(
            crate::kernel::KernelType::Program(T::Int32.program_type()),
            Variable(1017111),
        );
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(T::Int32, B::Multiply, [root.clone(), root]);
        }
        let facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.simplify_machine_operand_under_assumptions(V::Shared(&root), T::Int32)
        });
        assert_eq!(
            result.operand_view().retain(T::Int32),
            V::Shared(&root).retain(T::Int32)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn floating_point_checks_visit_shared_arithmetic_once() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let variable = int32_variable(1017112);
        let mut root =
            KernelTerm::float_convert(format, T::Int32.program_type(), variable.clone()).unwrap();
        for _ in 0..depth {
            root = KernelTerm::float_binary(format, FloatBinaryOperator::Add, [root.clone(), root])
                .unwrap();
        }
        let facts = PureFactContext::new().assume_condition_field(
            int32_relation(CompareRelation::Equal, &variable, &int32(0)),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.simplify_float_operand_under_assumptions(FloatOperandView::Shared(&root))
        });
        assert_eq!(FloatOperandView::Shared(&result).literal_bits(), Some(0));
        assert!(!variable.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}
