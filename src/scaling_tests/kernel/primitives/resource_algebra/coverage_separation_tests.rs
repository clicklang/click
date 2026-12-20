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
    use crate::kernel::test_terms as t;
    let separation = |left: MemoryRange, right: MemoryRange| Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(left)),
        right: Box::new(Resource::Memory(right)),
    };
    let mut works = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(9_889_001));
        let n = t::uint64_var(Variable(9_889_002));
        let count = t::uint64_var(Variable(9_889_003));
        let window = |offset: crate::kernel::KernelTerm, length| {
            t::uint64_range(
                base.offset_by_typed_elements(t::view(&offset), 1, true, true),
                t::uint64_literal(0),
                length,
                1,
            )
        };
        let mut facts = PureFactContext::new()
            .assume_condition_field(
                t::root_condition::uint64_less_equal(n.clone(), t::uint64_literal(i64::MAX as u64)),
                true,
            )
            .assume_condition_field(
                t::root_condition::uint64_less_equal(count.clone(), n.clone()),
                true,
            );
        for index in 0..size {
            facts = facts.assume_proposition(separation(
                window(
                    t::uint64_var(Variable(9_890_000 + index)),
                    t::uint64_literal(8),
                ),
                t::wide_range(
                    Address::symbolic(Variable(9_891_000 + index)),
                    t::uint64_literal(0),
                    t::uint64_literal(8),
                    1,
                ),
            ));
        }
        let held = t::uint64_range(base.clone(), t::uint64_literal(0), n.clone(), 1);
        let read = window(
            t::uint64_binary(
                crate::kernel::MachineBinaryOp::Subtract,
                n.clone(),
                count.clone(),
            ),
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
