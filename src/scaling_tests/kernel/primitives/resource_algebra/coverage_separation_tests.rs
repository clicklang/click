/// A generic resource can read its own viewed T while its body is being
/// formed, before there is a graph of equality classes. No other object,
/// differently sized type or write is authorized by that read.
#[test]
fn a_view_of_an_abstract_object_is_readable_by_base() {
    use crate::kernel::{ProgramType, ResourceContext, ResourceFact, TypeParameterName};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let object = |i, name: &str| {
            MemoryRange::access(
                Address::symbolic(Variable(i)),
                ProgramType::Parameter(TypeParameterName::intern(name)),
            )
        };
        let selected = object(0, "T");
        let unrelated = object(size, "T");
        let other = object(0, "U");
        let held = ResourceContext::new()
            .unchecked_with_facts((0..size).map(|i| ResourceFact::view_memory(object(i, "T"))));
        let repeated = held
            .clone()
            .unchecked_with_facts((0..size).map(|_| ResourceFact::view_memory(selected.clone())));
        let returned = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own_memory(selected.clone()))
            .unchecked_with_facts((0..size).map(|_| ResourceFact::view_memory(other.clone())));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(held.permits_object_access(&selected, false, &facts));
            assert!(returned.permits_object_access(&selected, false, &facts));
            assert!(!returned.permits_object_access(&other, true, &facts));
            assert!(repeated.permits_object_access(&selected, false, &facts));
            assert!(!repeated.permits_object_access(&selected, true, &facts));
            assert!(!repeated.permits_object_access(&other, false, &facts));
            assert!(!held.permits_object_access(&selected, true, &facts));
            assert!(!held.permits_object_access(&unrelated, false, &facts));
            assert!(!held.permits_object_access(&other, false, &facts));
        });
        samples.push(work);
    }
    assert!(
        samples[0] > 0 && samples.iter().all(|w| *w <= samples[0] + 16),
        "{samples:?}"
    );
}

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

/// An access inside a held array is found by one ordered lookup, however many
/// arrays and views stand beside it under the same symbolic base, and only by
/// a range that holds all of its bytes.
#[test]
fn an_access_inside_a_constant_range_is_one_lookup() {
    let root = Address::symbolic(Variable(0));
    let array = |i: u32| {
        crate::kernel::test_terms::int32_width_range(root.offset_by_bytes(i * 32), 0, 4, 4)
    };
    let mut samples = Vec::new();
    for size in [16u32, 64, 256] {
        let held = ResourceContext::new()
            .unchecked_with_facts((0..size).map(|i| ResourceFact::own_memory(array(2 * i))))
            .unchecked_with_facts((0..size).map(|i| ResourceFact::view_memory(array(2 * i + 1))));
        let at = |i: u32, byte: u32| root.offset_by_bytes(i * 32 + byte);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (i, owned) in [(size, true), (size + 1, false)] {
                for byte in [0, 4, 12] {
                    let (fact, range) = held
                        .memory_covering_constant_access(&at(i, byte), 4)
                        .expect("the array holds its element");
                    assert_eq!((fact.is_own(), range), (owned, &array(i)));
                }
                for byte in [14, 16, 28] {
                    assert!(
                        held.memory_covering_constant_access(&at(i, byte), 4)
                            .is_none()
                    );
                }
            }
        });
        samples.push(work);
    }
    assert!(
        samples[0] > 0 && samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}
