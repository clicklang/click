/// Whether a held range covers a required one is decided by the covering
/// routes alone. A stated separation used to veto every coverage they
/// proved, and asking it walked each separation filed under the ranges'
/// blocks unless their bytes overlapped by constants. A call that reads a
/// symbolic window of a view whose end is symbolic then paid for every
/// separation stated about other windows of that block: in a nested loop of
/// a real proof one call step spent most of its work there. Hold the covered
/// pair fixed and grow those related separations.
#[test]
fn range_coverage_ignores_related_separations() {
    let separation = |left: MemoryRange, right: MemoryRange| Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(left)),
        right: Box::new(Resource::Memory(right)),
    };
    let mut works = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(9_889_001));
        let n = OldMachineTerm::var(Variable(9_889_002));
        let count = OldMachineTerm::var(Variable(9_889_003));
        let window = |offset: OldMachineTerm, length: OldMachineTerm| {
            MemoryRange::new_wide(
                base.offset_by_typed_elements(
                    crate::kernel::MachineOperandView::Old(&offset),
                    1,
                    true,
                    true,
                ),
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
                crate::kernel::MachineOperandView::Old(&length),
                1,
            )
        };
        let mut facts = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::uint64_less_equal(
                    n.clone(),
                    OldMachineTerm::uint64_constant(i64::MAX as u64),
                ),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::uint64_less_equal(count.clone(), n.clone()),
                true,
            );
        for index in 0..size {
            facts = facts.assume_proposition(separation(
                window(
                    OldMachineTerm::var(Variable(9_890_000 + index)),
                    OldMachineTerm::uint64_constant(8),
                ),
                MemoryRange::new_wide(
                    Address::symbolic(Variable(9_891_000 + index)),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(8)),
                    1,
                ),
            ));
        }
        let held = MemoryRange::new_wide(
            base.clone(),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
            crate::kernel::MachineOperandView::Old(&n),
            1,
        );
        let read = window(
            OldMachineTerm::uint64_subtract(n.clone(), count.clone()),
            count,
        );
        let (covered, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory_range_covers(&held, &read, &facts)
        });
        assert!(covered, "the held range covers the read at size {size}");
        works.push((size, work));
    }
    let (_, first) = works[0];
    for &(size, work) in &works[1..] {
        assert!(
            work <= first + 16,
            "coverage grows with related separations at {size}: {works:?}"
        );
    }
}
