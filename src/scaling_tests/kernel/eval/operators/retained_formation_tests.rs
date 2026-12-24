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
    check_address_order_work(MachineIntegerType::Int32, false);
}

#[test]
fn ordering_wide_offsets_reuses_the_selected_indices() {
    check_address_order_work(MachineIntegerType::UInt64, true);
}

fn check_address_order_work(ty: MachineIntegerType, same_origin: bool) {
    let mut samples = vec![];
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut index =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(993301));
        for _ in 0..size {
            index =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [index.clone(), index]);
        }
        let index = MachineOperandView::Shared(&index).retain(ty);
        let base = AddressBase::Symbolic(Variable(993302));
        let [left, right] = if same_origin {
            [
                Address::new(base.clone(), AddressOffset::int64_scaled(index, 4, true)),
                Address::new(base, AddressOffset::constant(0)),
            ]
        } else {
            let offset = AddressOffset::int32_scaled(index, 4);
            [base, AddressBase::Symbolic(Variable(993303))]
                .map(|origin| Address::new(origin, offset.clone()))
        };
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            pointer_order_condition(&left, &right, 4, ComparisonOperator::LessThan)
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= p[0] + 10), "{samples:?}");
}
