#[test]
fn constructed_normalization_bounds_neighbours_and_ignores_alias_classes() {
    for axis in ["duplicates", "adjacent", "aliases"] {
        let mut samples = Vec::new();
        for count in [4_u32, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let pointer = Address::symbolic(Variable(8_853_000));
            let mut facts = PureFactContext::new();
            if axis == "aliases" {
                for index in 0..count {
                    facts = facts.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &pointer.clone(),
                            &Address::symbolic(Variable(8_853_100 + u64::from(index))),
                        ),
                        true,
                    );
                }
            }
            let ranges = if axis == "aliases" { 2 } else { count };
            let context = ResourceContext::new_with_equalities(&facts).unchecked_with_facts(
                (0..ranges).map(|index| {
                    let start = if axis == "duplicates" { 0 } else { index };
                    ResourceFact::View(Resource::Memory(
                        crate::kernel::test_terms::int32_literal_range(
                            pointer.clone(),
                            start,
                            start + 1,
                        ),
                    ))
                }),
            );
            let (normalized, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast = crate::kernel::search::FastOperationScope::enter(
                    "constructed body normalization",
                );
                context.normalized_without_discovery(&facts)
            });
            assert_eq!(normalized.facts().len(), 1);
            samples.push(work);
        }
        if axis == "aliases" {
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 32),
                "{axis}: {samples:?}"
            );
        } else {
            assert!(samples[2] <= samples[0] * 24 + 64, "{axis}: {samples:?}");
        }
    }
}

#[test]
fn singleton_normalization_retains_occurrences_without_alias_discovery() {
    let mut samples = Vec::new();
    for count in [4_u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let p = Address::symbolic(Variable(8_963_000));
        let facts = (0..count).fold(PureFactContext::new(), |facts, i| {
            facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &p.clone(),
                    &Address::symbolic(Variable(8_963_100 + i)),
                ),
                true,
            )
        });
        let owner =
            ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(p, 0, 1));
        let context =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(owner.clone());
        let occurrence = context.unique_owned_occurrence_for_fact(&owner).unwrap().0;
        let (normalized, work) = crate::instrumentation::measure_deterministic_work(|| {
            let _fast = crate::kernel::search::FastOperationScope::enter(
                "singleton ownership normalization",
            );
            context.normalized(&facts)
        });
        assert_eq!(
            normalized.owned_fact_for_occurrence(occurrence),
            Some(&owner)
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "singleton aliases: {samples:?}"
    );
}

#[test]
fn constructed_normalization_omits_only_proven_empty_ranges() {
    use crate::kernel::test_terms as t;
    let start = t::int32_variable(8_968_000);
    let end = t::int32_variable(8_968_001);
    let range = ResourceFact::own_memory(t::int32_width_range(
        Address::symbolic(Variable(8_968_002)),
        &start,
        &end,
        4,
    ));
    let equal = |left, right| {
        StoredConditionTerm::machine_compare(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [t::view(&left), t::view(&right)],
        )
    };
    let work = [4_u64, 16, 64].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = (0..count).fold(PureFactContext::new(), |facts, index| {
            let adjacent = t::int32_variable(8_968_100 + index);
            let unrelated = t::int32_variable(8_968_200 + index);
            facts
                .assume_condition_field(equal(end.clone(), adjacent), true)
                .assume_condition_field(
                    t::root_condition::signed_less_equal(t::int32_literal(0), unrelated),
                    true,
                )
        });
        let retained = coalesce_written_resource_descriptions(vec![range.clone()], &facts);
        assert_eq!(retained, std::slice::from_ref(&range));
        let facts = facts.assume_condition_field(equal(start.clone(), end.clone()), true);
        let (empty, work) = crate::instrumentation::measure_deterministic_work(|| {
            coalesce_written_resource_descriptions(vec![range.clone()], &facts)
        });
        assert!(empty.is_empty());
        work
    });
    assert_eq!(work, [work[0]; 3], "empty-range normalization: {work:?}");
}

/// The pieces a normalization removes leave no footprint of their own: only
/// the final set is prepared, however many pieces were joined.
#[test]
fn normalization_prepares_only_the_final_footprint() {
    let samples = [4_u32, 16, 64].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(8_973_000));
        let facts = PureFactContext::new();
        let context = ResourceContext::new_with_equalities(&facts).unchecked_with_facts(
            (0..count).map(|start| {
                ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                    pointer.clone(),
                    start,
                    start + 1,
                ))
            }),
        );
        let before = crate::kernel::primitives::canonical_fact_set::footprint_builds();
        let normalized = context.normalized_without_discovery(&facts);
        let builds = crate::kernel::primitives::canonical_fact_set::footprint_builds() - before;
        assert_eq!(normalized.facts().len(), 1);
        builds
    });
    assert_eq!(samples, [1; 3]);
}

/// Overlap refusals read the prepared footprint. After a normalization it
/// must hold the joined range and nothing of the pieces that were removed.
#[test]
fn a_removed_piece_leaves_the_prepared_footprint() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::symbolic(Variable(8_974_000));
    let facts = PureFactContext::new();
    let range =
        |start, end| crate::kernel::test_terms::int32_literal_range(pointer.clone(), start, end);
    let owner = |start, end| ResourceFact::own_memory(range(start, end));
    let zero = ResourceFact::own_quantity(
        Resource::Memory(range(10, 11)),
        crate::kernel::test_terms::stored(KernelTerm::int32_literal(0)),
    );
    let normalized = ResourceContext::new_with_equalities(&facts)
        .unchecked_with_facts([owner(0, 1), zero, owner(1, 2)])
        .normalized_without_discovery(&facts);
    let expected = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(owner(0, 2));
    expected.prepare_boundary_footprints();
    let footprint = |context: &ResourceContext| context.storage.index.boundary_memory.footprint();
    assert_eq!(footprint(&normalized), footprint(&expected));
    // The removed piece no longer blocks its range; the joined one still does.
    assert!(
        normalized
            .clone()
            .try_compose_with_fact(owner(10, 11), &facts)
            .is_ok()
    );
    assert!(
        normalized
            .try_compose_with_fact(owner(1, 2), &facts)
            .is_err()
    );
}

#[test]
fn ranges_that_meet_as_written_are_not_searched_for_inside_each_other() {
    use crate::kernel::test_terms as t;
    // No fact orders the bounds, so the two do not join. The other names of
    // the base are what a containment search would try.
    let work = [4_u64, 16, 64].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(8_969_000));
        let middle = t::int32_variable(8_969_001);
        let end = t::int32_variable(8_969_002);
        let part = |start: &KernelTerm, end: &KernelTerm| {
            ResourceFact::own_memory(t::int32_width_range(base.clone(), start, end, 4))
        };
        let parts = [part(&t::int32_literal(0), &middle), part(&middle, &end)];
        let facts = (0..count).fold(PureFactContext::new(), |facts, index| {
            facts
                .assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &base,
                        &Address::symbolic(Variable(8_969_100 + index)),
                    ),
                    true,
                )
                .assume_condition_field(
                    t::root_condition::signed_less_equal(
                        t::int32_variable(8_969_200 + index),
                        middle.clone(),
                    ),
                    true,
                )
        });
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            coalesce_written_resource_descriptions(parts.to_vec(), &facts)
        });
        assert_eq!(kept, parts);
        work
    });
    assert_eq!(work, [work[0]; 3], "ranges that meet: {work:?}");
    assert!(work[0] <= 512, "ranges that meet: {work:?}");
}
