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
fn an_offset_in_a_constant_size_is_bounded_without_visiting_other_facts() {
    let mut samples = Vec::new();
    for size in [64u64, 256, 1024] {
        let _session = VerificationSession::enter();
        let int64 = MachineIntegerType::Int64;
        // Element `k` of eight-byte structs: `(int64)k * 8` bytes.
        let element = |index: &KernelTerm| {
            let bytes = KernelTerm::machine_binary_shared(
                int64,
                MachineBinaryOp::Multiply,
                [index.clone(), t::int64_literal(8)],
            );
            AddressOffset::int64_scaled(MachineOperandView::Shared(&bytes).retain(int64), 1, false)
        };
        let index = |id| t::machine_variable(int64, Variable(id));
        let ordered = |facts: PureFactContext, low: KernelTerm, high: KernelTerm| {
            facts.assume_condition_field(
                crate::kernel::machine_integer::comparison::condition_for_operand_views(
                    int64,
                    CompareRelation::LessEqual,
                    [
                        MachineOperandView::Shared(&low),
                        MachineOperandView::Shared(&high),
                    ],
                ),
                true,
            )
        };
        let mut facts = PureFactContext::new();
        for id in (1018400..1018402).chain(1018500..1018500 + size) {
            facts = ordered(facts, t::int64_literal(0), index(id));
            facts = ordered(facts, index(id), t::int64_literal(3));
        }
        // Many indexes below `i`, of which the query names one.
        for id in 1018500..1018500 + size {
            facts = ordered(facts, index(id), index(1018400));
        }
        let (i, j, below) = (index(1018400), index(1018401), index(1018500));
        let shift = |offset: AddressOffset, bytes| {
            AddressOffset::add(offset, AddressOffset::constant(bytes))
        };
        let minus = |term: &KernelTerm| {
            element(&KernelTerm::machine_binary_shared(
                int64,
                MachineBinaryOp::Subtract,
                [t::int64_literal(0), term.clone()],
            ))
        };
        let within = |offset: AddressOffset, size, width| {
            facts.proves_offset_within_constant_size(&offset, size, width)
        };
        // Build the difference graph once, outside the measurement.
        assert!(within(element(&i), 32, 8));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(!within(element(&i), 32, 9));
            assert!(within(shift(element(&i), 8), 40, 8));
            assert!(!within(shift(element(&i), 8), 32, 8));
            assert!(!within(shift(element(&i), -8), 32, 8));
            assert!(within(AddressOffset::add(element(&i), element(&j)), 56, 8));
            assert!(!within(AddressOffset::add(element(&i), element(&j)), 48, 8));
            // `below <= i` bounds the difference; nothing orders `j`.
            assert!(within(
                AddressOffset::add(element(&i), minus(&below)),
                32,
                8
            ));
            assert!(!within(AddressOffset::add(element(&i), minus(&j)), 32, 8));
            // An index with no bounds.
            assert!(!within(element(&index(1029999)), u32::MAX, 1));
        });
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn an_offset_of_many_indexes_is_summed_linearly() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let mut facts = PureFactContext::new();
        let mut offset = AddressOffset::constant(0);
        for id in 1018600..1018600 + size {
            let index = t::uint64_var(Variable(id));
            facts = facts.assume_condition_field(
                t::conditions::uint64_less_equal(index.clone(), t::uint64_literal(1)),
                true,
            );
            let index = MachineOperandView::Shared(&index).retain(MachineIntegerType::UInt64);
            offset = AddressOffset::add(offset, AddressOffset::int64_scaled(index, 8, true));
        }
        let bytes = u32::try_from(size * 8 + 8).unwrap();
        assert!(facts.proves_offset_within_constant_size(&offset, bytes, 8));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(!facts.proves_offset_within_constant_size(&offset, bytes - 1, 8));
        });
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

/// `base + 4 + i * 4` in `base[0..n]`, beside other bounded values and more
/// bounds of `i` and `n` themselves, whether the access fits or not.
#[test]
fn a_wide_index_past_a_start_reads_only_its_own_bounds() {
    let int32 = MachineIntegerType::Int32;
    let work = |unrelated: u64, related: u64| {
        let _session = VerificationSession::enter();
        let index = |id| t::uint64_var(Variable(id));
        let below = |index: &KernelTerm, high| {
            t::conditions::uint64_less_equal(index.clone(), t::uint64_literal(high))
        };
        let (i, n) = (
            index(1018700),
            t::machine_variable(int32, Variable(1018701)),
        );
        let at_least = |low: u64| {
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                int32,
                CompareRelation::LessEqual,
                [
                    MachineOperandView::Shared(&int32_literal(low as u32)),
                    MachineOperandView::Shared(&n),
                ],
            )
        };
        let mut facts = PureFactContext::new()
            .assume_condition_field(below(&i, 4), true)
            .assume_condition_field(at_least(600), true);
        for other in 0..unrelated {
            facts = facts.assume_condition_field(below(&index(1019000 + other), other), true);
        }
        for other in 0..related {
            facts = facts
                .assume_condition_field(below(&i, 5 + other), true)
                .assume_condition_field(at_least(other), true);
        }
        let base = Address::new("wide_past_a_start".into(), AddressOffset::constant(0));
        let i = MachineOperandView::Shared(&i).retain(MachineIntegerType::UInt64);
        let access = base.offset_by_bytes(4).with_offset(AddressOffset::add(
            AddressOffset::constant(4),
            AddressOffset::int64_scaled(i, 4, true),
        ));
        let zero = int32_literal(0);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let within = |start: &KernelTerm| {
                facts.bounded_access_in_range(
                    &access,
                    4,
                    &base,
                    [start, &n].map(MachineOperandView::Shared),
                    4,
                )
            };
            assert!(within(&zero));
            assert!(!within(&int32_literal(2)));
        });
        work
    };
    let expected = work(1, 1);
    for size in [16, 128] {
        assert!(work(size, 1) <= expected + 8, "unrelated {size}");
        assert!(work(1, size) <= expected + 8, "related {size}");
    }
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
