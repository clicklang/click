use crate::kernel::test_terms::int32_literal;
#[test]
fn retained_delta_and_affine_queries_scale_with_the_selected_dag() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let base = Address::new("shared_delta_scaling".into(), AddressOffset::constant(0));
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(1018310),
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Subtract,
                    [root.clone(), root.clone()],
                );
                let index = MachineOperandView::Shared(&root).retain(MachineIntegerType::Int32);
                let pointer = base.offset_by_shared_elements(index.clone(), 4);
                let delta = pointer
                    .exact_element_delta_from_base(&base, 4, None)
                    .unwrap();
                assert_eq!(delta.index, index);
                assert_eq!(delta.as_index_term(), Some(index));
            }
            assert_eq!(
                affine_bitvector_difference_constant_views(
                    MachineOperandView::Shared(&root),
                    MachineOperandView::Shared(&int32_literal(0))
                ),
                Some(0)
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn wide_coordinate_reconstruction_retains_cold_index_dags() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let base = Address::new("wide_shared_indices".into(), AddressOffset::constant(0));
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::UInt64.program_type()),
            Variable(1018321),
        );
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let index = MachineOperandView::Shared(&root).retain(MachineIntegerType::UInt64);
        let pointer = base.with_offset(AddressOffset::int64_scaled(index.clone(), 8, true));
        let facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                pointer.shared_wide_element_index_from_base(&base, 8),
                Some(index.clone())
            );
            assert_eq!(
                facts.shared_wide_element_index_of_access(&pointer, &base, 8),
                Some(index)
            );
            assert!(
                facts
                    .shared_wide_element_index_of_access(&pointer, &base, 4)
                    .is_none()
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

/// A resource step tests an access against every range it holds, and most
/// ranges refuse it by order. Whether the end of a two-element access fits an
/// `int32` is a full decision, which once doubled the work of folding many
/// buffers: only a range whose order holds may ask for it.
#[test]
fn only_a_range_that_holds_the_order_asks_for_an_exact_end() {
    let _session = VerificationSession::enter();
    let variable = |id| {
        KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(id),
        )
    };
    let at_most = |left: &KernelTerm, right: &KernelTerm| {
        index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Shared(left),
            MachineOperandView::Shared(right),
        )
    };
    let base = Address::new("refused_access_end".into(), AddressOffset::constant(0));
    let (zero, position) = (int32_literal(0), variable(1018331));
    let pointer = base.offset_by_shared_elements(
        MachineOperandView::Shared(&position).retain(MachineIntegerType::Int32),
        4,
    );
    for size in [4u64, 16, 64] {
        let facts = PureFactContext::new()
            .assume_condition_field(at_most(&zero, &position), true)
            .assume_condition_field(at_most(&position, &int32_literal(6)), true);
        let decisions = |end: &KernelTerm, accepted| {
            let before = EXACT_END_DECISIONS.with(|decisions| decisions.get());
            let holds = facts.pointer_access_in_range(
                &pointer,
                8,
                &base,
                RangeBound::View(MachineOperandView::Shared(&zero)),
                RangeBound::View(MachineOperandView::Shared(end)),
                4,
            );
            assert_eq!(holds, accepted);
            EXACT_END_DECISIONS.with(|decisions| decisions.get()) - before
        };
        let refused: usize = (0..size)
            .map(|range| decisions(&variable(1018340 + range), false))
            .sum();
        assert_eq!(refused, 0, "{size} ranges of unknown length");
        assert_eq!(decisions(&int32_literal(8), true), 1);
    }
}
