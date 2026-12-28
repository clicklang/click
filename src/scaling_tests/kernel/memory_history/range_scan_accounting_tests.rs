#[test]
fn disjoint_write_range_visits_are_charged_even_for_distinct_blocks() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::new("local:read".into(), AddressOffset::constant(0));
    let assumptions = PureFactContext::new();
    for size in [1usize, 8, 32, 64] {
        let ranges: Vec<_> = (0..size)
            .map(|index| {
                crate::kernel::test_terms::int32_width_range(
                    Address::new(
                        format!("local:write-{index}").into(),
                        AddressOffset::constant(0),
                    ),
                    0,
                    4,
                    1,
                )
            })
            .collect();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                assert!(
                    typed_ranges_disjoint_from_pointer_evidence(&ranges, &pointer, 4, &assumptions)
                        .is_some()
                );
            }
        });
        assert_eq!(
            work,
            size * size,
            "each query must charge each visited range"
        );
        let (_, one_query) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                typed_ranges_disjoint_from_pointer_evidence(&ranges, &pointer, 4, &assumptions)
                    .is_some()
            );
        });
        assert_eq!(one_query, size);
        let object = MemoryRange::access(
            pointer.clone(),
            ProgramType::Parameter(crate::kernel::TypeParameterName::intern("T")),
        );
        let (_, whole_object) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(writes_miss_object(&ranges, &object, &assumptions));
        });
        assert_eq!(whole_object, size);
    }
    let overlapping = crate::kernel::test_terms::int32_width_range(pointer.clone(), 0, 4, 1);
    let refusal_work = |size| {
        crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                typed_ranges_disjoint_from_pointer_evidence(
                    &vec![overlapping.clone(); size],
                    &pointer,
                    4,
                    &assumptions
                )
                .is_none()
            );
        })
        .1
    };
    assert_eq!(
        refusal_work(1),
        refusal_work(64),
        "a refusal must not charge unvisited ranges"
    );
}

#[test]
fn one_abstract_cell_probes_the_exact_ranges_of_a_call() {
    use crate::kernel::{TypeParameterName, Variable};
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::symbolic(Variable(21));
    let write =
        |index| crate::kernel::test_terms::int32_literal_range(base.clone(), index, index + 1);
    let cell = MemoryRange::access(
        Address::symbolic(Variable(19)),
        ProgramType::Parameter(TypeParameterName::intern("T")),
    );
    let work = [16, 64, 256].map(|size| {
        let mut facts = PureFactContext::new();
        for index in 0..size {
            facts = facts.assume_proposition(Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(cell.clone())),
                right: Box::new(Resource::Memory(write(index))),
            });
        }
        let hit = write(size - 1);
        let miss = write(size);
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(writes_miss_object(&[hit], &cell, &facts));
            assert!(!writes_miss_object(&[miss], &cell, &facts));
        });
        cost
    });
    assert!(
        work[0] > 0 && work.iter().all(|cost| *cost <= work[0] + 8),
        "{work:?}"
    );
}
