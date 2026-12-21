use super::*;

#[test]
fn growing_coordinate_guards_retain_shared_indices_without_exports() {
    use MachineIntegerType as T;
    for ty in [T::Int32, T::Int64, T::UInt64] {
        let mut samples = vec![];
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut index =
                KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(993300));
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..size {
                    index = KernelTerm::machine_binary_shared(
                        ty,
                        MachineBinaryOp::Add,
                        [index.clone(), index],
                    );
                    let value = MachineOperandView::Shared(&index).retain(ty);
                    let offset = if ty == T::Int32 {
                        AddressOffset::int32_scaled(value, 4)
                    } else {
                        AddressOffset::int64_scaled(value, 4, ty == T::UInt64)
                    };
                    let mut guards = vec![];
                    let result =
                        exact_pointer_offset_i64_with_guards(&offset.clone(), &mut guards).unwrap();
                    assert!(result.shared_operand().is_some());
                    assert!(!guards.is_empty());
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            samples.push(work);
        }
        assert!(
            samples.windows(2).all(|p| p[1] <= 5 * p[0] + 100),
            "{ty:?}: {samples:?}"
        );
    }
}

#[test]
fn ordering_independent_origins_reuses_the_selected_offsets() {
    let mut samples = vec![];
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut index =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(993301));
        for _ in 0..size {
            index =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [index.clone(), index]);
        }
        let offset = AddressOffset::int32_scaled(MachineOperandView::Shared(&index).retain(ty), 4);
        let [left, right] = [993302, 993303]
            .map(|id| Address::new(AddressBase::Symbolic(Variable(id)), offset.clone()));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            pointer_order_condition(&left, &right, 4, ComparisonOperator::LessThan).unwrap()
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= p[0] + 10), "{samples:?}");
}
