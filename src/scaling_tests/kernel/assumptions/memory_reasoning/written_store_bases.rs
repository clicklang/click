// Store footprint selection reads the written bases, not their alias classes.
#[test]
fn ownership_footprint_does_not_walk_pointer_aliases() {
    for related in [false, true] {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let pointer = |i| Address::symbolic(Variable(991_000 + i));
            let owner = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_literal_range(pointer(0), 0, 2),
            ));
            let mut facts = PureFactContext::new()
                .assume_proposition(Proposition::ResourceComposition(owner.clone()))
                .with_store_owner(Some(owner));
            for i in 1..=size {
                let base = if related { pointer(0) } else { pointer(2 * i) };
                facts = facts.assume_condition_field(
                    StoredConditionTerm::address_equal(&base, &pointer(2 * i + 1)),
                    true,
                );
            }
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    assert!(
                        matches!(facts.owned_store_footprint(&pointer(0), 4), OwnedStoreFootprint::Members(m) if m.len() == 1)
                    );
                    assert!(
                        matches!(facts.owned_store_footprint(&pointer(3), 4), OwnedStoreFootprint::Members(m) if m.is_empty())
                    );
                }
            });
            samples.push((size, work));
        }
        assert!(
            samples.iter().all(|(_, work)| *work <= 200),
            "related={related}: {samples:?}"
        );
        eprintln!("written store ownership related={related}: {samples:?}");
    }
}

/// One store through a pointer field preserves the adjacent scalar, even
/// when normalizing leaves many separate fields at the same written base.
#[test]
fn mixed_width_store_owners_use_the_access_offset() {
    let mut samples = Vec::new();
    for n in [8u32, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let record = Address::symbolic(Variable(992_000));
        let target = Address::symbolic(Variable(992_001));
        let mut resources = ResourceContext::new();
        for index in 0..n {
            let width = if index % 2 == 0 { 8 } else { 4 };
            let start = index * 8 / width;
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                MemoryRange::new_with_element_width(
                    record.clone(),
                    &crate::kernel::test_terms::int32_literal(start),
                    &crate::kernel::test_terms::int32_literal(start + 1),
                    width,
                ),
            ));
        }
        resources = resources.unchecked_with_fact(ResourceFact::own_memory(MemoryRange::new(
            target.clone(),
            &crate::kernel::test_terms::int32_literal(0u32),
            &crate::kernel::test_terms::int32_literal(1u32),
        )));
        let facts = PureFactContext::new()
            .assume_proposition(Proposition::ResourceComposition(resources.clone()))
            .with_store_owner(Some(resources));
        let field = record.offset_by_bytes((n - 1) * 8);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let write = facts.owned_store_footprint(&target, 4);
            assert!(facts.access_owned_apart_from_store(&write, &target, &field, 4));
            assert!(!facts.access_owned_apart_from_store(&write, &target, &field, 5));
            let write = facts.owned_store_footprint(&field, 4);
            assert!(facts.access_owned_apart_from_store(&write, &field, &target, 4));
            assert!(!facts.access_owned_apart_from_store(&write, &field, &field, 4));
        });
        samples.push((n, work));
    }
    eprintln!("mixed-width field selection: {samples:?}");
    assert!(
        samples
            .iter()
            .all(|(n, work)| *work <= 192 + 32 * n.ilog2() as usize),
        "{samples:?}"
    );
}
