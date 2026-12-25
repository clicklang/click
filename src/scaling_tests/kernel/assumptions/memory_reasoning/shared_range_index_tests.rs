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

#[test]
fn a_wide_struct_index_is_bounded_without_visiting_other_facts() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let base = Address::new("wide_struct_index".into(), AddressOffset::constant(0));
        // `&base[k]` for eight-byte structs: `(int64)k * 8` bytes.
        let element = |id| {
            let bytes = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int64,
                MachineBinaryOp::Multiply,
                [t::uint64_var(Variable(id)), t::int64_literal(8)],
            );
            base.with_offset(AddressOffset::int64_scaled(
                MachineOperandView::Shared(&bytes).retain(MachineIntegerType::Int64),
                1,
                false,
            ))
        };
        let below = |facts: PureFactContext, id, bound| {
            facts.assume_condition_field(
                t::conditions::uint64_less_equal(
                    t::uint64_var(Variable(id)),
                    t::uint64_literal(bound),
                ),
                true,
            )
        };
        let mut facts = below(PureFactContext::new(), 1018400, 3);
        facts = below(facts, 1018401, 4);
        for other in 0..size {
            facts = below(facts, 1018500 + other, 3);
        }
        let covers = |id, width| {
            facts.proves_loadable_cell_from_region(
                &base,
                MachineOperandView::Shared(&int32_literal(32)),
                &element(id),
                width,
            )
        };
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            // Whole structs and single fields of four elements.
            assert!(covers(1018400, 8) && covers(1018400, 4));
            assert!(!covers(1018400, 9));
            assert!(!covers(1018401, 8) && !covers(1018402, 4));
        });
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}
