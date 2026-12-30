#[test]
fn rebased_wide_bounds_retain_cold_coordinate_dags() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let base = Address::new("wide_bound_scaling".into(), AddressOffset::constant(0));
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1018502));
        for _ in 0..size {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        let index = MachineOperandView::Shared(&root).retain(ty);
        let range = crate::kernel::test_terms::wide_range(
            base.with_offset(AddressOffset::int64_scaled(index.clone(), 8, true)),
            crate::kernel::test_terms::uint64_literal(0),
            crate::kernel::test_terms::uint64_literal(1),
            8,
        );
        let facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let ((first, last), work) = crate::instrumentation::measure_deterministic_work(|| {
            shared_rebased_wide_bounds(&range, &base, &facts).unwrap()
        });
        assert_eq!(first, index);
        let Some((found, op, [left, right])) = last.operand_view().binary() else {
            panic!("shared endpoint addition")
        };
        assert_eq!(found, ty);
        assert_eq!(op, MachineBinaryOp::Add);
        assert_eq!(left.retain(ty), index);
        assert_eq!(right.uint64_constant(), Some(1));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn wide_normalization_candidates_keep_shared_endpoint_keys() {
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1081501));
        for _ in 0..size {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        let index = MachineOperandView::Shared(&root).retain(MachineIntegerType::Int64);
        let base = Address::new(
            "normalization-shared-index".into(),
            AddressOffset::raw_add(
                AddressOffset::constant(7),
                AddressOffset::int64_scaled(index.clone(), 8, true),
            ),
        );
        let fact = |start, end| {
            ResourceFact::own_memory(crate::kernel::test_terms::wide_range(
                base.clone(),
                crate::kernel::test_terms::uint64_literal(start),
                crate::kernel::test_terms::uint64_literal(end),
                8,
            ))
        };
        let first = fact(0, 1);
        let next = fact(1, 2);
        let gap = fact(3, 4);
        let facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut index = ResourceNormalizationIndex::default();
            index.insert(1, &next);
            index.insert(2, &gap);
            assert_eq!(index.candidates_after(0, &first, &facts), vec![1]);
            index.remove(1, &next);
            assert!(index.candidates_after(0, &first, &facts).is_empty());
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!index.has_boxed_operand());
        costs.push(work);
    }
    assert!(costs[1] <= costs[0] * 5 + 100, "{costs:?}");
    assert!(costs[2] <= costs[1] * 5 + 100, "{costs:?}");
}

/// Covering a `uint64` byte window of a member from an `int32`-counted struct
/// owner reads the two ranges' endpoints. Unrelated facts and facts about the
/// same block's other bounds do not add work.
#[test]
fn int32_owner_covering_a_wide_member_window_ignores_ambient_facts() {
    use crate::kernel::test_terms as t;
    let (mut hits, mut misses) = (Vec::new(), Vec::new());
    for size in [16u32, 64, 256] {
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(1_018_600));
        let member = base.with_offset(AddressOffset::constant(4));
        let mut facts = PureFactContext::new();
        for i in 0..size {
            let count = t::uint64_var(Variable(1_018_700 + u64::from(i)));
            facts = facts.assume_condition_field(
                t::root_condition::uint64_less_equal(count, t::uint64_literal(16)),
                true,
            );
        }
        let owner = t::int32_width_range(base, t::int32_literal(0u32), t::int32_literal(1u32), 20);
        let window = |start, end| {
            t::wide_range(
                member.clone(),
                t::uint64_literal(start),
                t::uint64_literal(end),
                1,
            )
        };
        let (inside, past) = (window(12, 16), window(12, 17));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(memory_range_covers(&owner, &inside, &facts));
        });
        hits.push(work);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(!memory_range_covers(&owner, &past, &facts));
        });
        misses.push(work);
    }
    crate::instrumentation::assert_constant_work(&hits);
    crate::instrumentation::assert_constant_work(&misses);
}

/// An `int32` range covers the same elements counted in `uint64` once its end
/// is known not to be negative. The sign is read from the maintained extrema:
/// neither unrelated counts nor more bounds on this one add work.
#[test]
fn a_nonnegative_int32_end_covers_its_uint64_spelling_at_constant_work() {
    use crate::kernel::test_terms as t;
    let (mut hits, mut misses) = (Vec::new(), Vec::new());
    for size in [64u64, 256, 1024] {
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(1_019_600));
        let count = t::int32_variable(1_019_601);
        let mut unsigned = PureFactContext::new();
        for i in 0..size {
            let other = t::int32_variable(1_019_700 + 2 * i);
            let larger = t::int32_variable(1_019_701 + 2 * i);
            for [low, high] in [[t::int32_literal(0), other], [count.clone(), larger]] {
                unsigned = unsigned
                    .assume_condition_field(t::root_condition::signed_less_equal(low, high), true);
            }
        }
        let signed = unsigned.clone().assume_condition_field(
            t::root_condition::signed_less_equal(t::int32_literal(0), count.clone()),
            true,
        );
        let owner = t::int32_width_range(base.clone(), t::int32_literal(0), count.clone(), 1);
        let wide = t::legacy_cast(MachineCastSpelling::UInt64FromInt32, count);
        let window = t::wide_range(base, t::uint64_literal(0), wide, 1);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(memory_range_covers(&owner, &window, &signed));
        });
        hits.push(work);
        // A negative count sign-extends to a huge one the range does not hold.
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(!memory_range_covers(&owner, &window, &unsigned));
        });
        misses.push(work);
    }
    crate::instrumentation::assert_constant_work(&hits);
    crate::instrumentation::assert_constant_work(&misses);
}
