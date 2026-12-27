// Scaling tests of `src/kernel/proof/facts.rs` (module `held_separation_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// Same-block unrelated members must not turn one selected observation
/// into a frame scan or an enumeration of ownership pairs.
#[test]
fn held_separation_uses_only_the_selected_members() {
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let resources = ResourceContext::new()
            .unchecked_with_facts((0..size).map(|index| ResourceFact::own(cell(index))));
        let state = ExecutionState::new().with_resource_context(resources);
        let facts = PureFactStore::default();
        let goal = separation(cell(size - 2), cell(size - 1));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let observed = facts.with_selected_held_resource_separation(&goal, &state);
            assert!(observed.contains(&goal));
            assert_eq!(observed.fact_count(), 1);
        });
        samples.push(work);
    }
    assert!(samples.iter().all(|work| *work > 0));
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "selected separation inspected unrelated ownership: {samples:?}"
    );
}

#[test]
fn held_field_separation_does_not_visit_unrelated_owners() {
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        // Keep term-bridge imports and range-key memos cold at every sample size.
        crate::kernel::clear_machine_observation_memo();
        crate::kernel::proof::fact_keys::clear_state_operand_keys();
        let state = ExecutionState::new().with_resource_context(
            ResourceContext::new().unchecked_with_facts(
                (0..size).map(|index| ResourceFact::own(range(index, 0, 6, 4))),
            ),
        );
        let goal = separation(range(size - 2, 1, 2, 8), range(size - 1, 0, 1, 8));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                PureFactStore::default()
                    .with_selected_held_resource_separation(&goal, &state)
                    .contains(&goal)
            );
        });
        samples.push(work);
    }
    assert!(samples.iter().all(|work| *work > 0));
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "selected fields visited unrelated owners: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn held_separation_transitive_alias_uses_the_shared_resource_index() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        // Start each size with the same cold keys as the field test above.
        crate::kernel::clear_machine_observation_memo();
        crate::kernel::proof::fact_keys::clear_state_operand_keys();
        let pointer = |index| {
            let Resource::Memory(range) = cell(index) else {
                unreachable!()
            };
            range.base().clone()
        };
        let link = |a, b| {
            Proposition::condition_is(
                StoredConditionTerm::address_equal(&pointer(a), &pointer(b)),
                true,
            )
        };
        let mut facts = PureFactStore::from_ordered(&[link(0, size + 1), link(size + 1, size + 2)]);
        for index in 0..size {
            facts = facts.with_fact(link(size + 10 + 2 * index, size + 11 + 2 * index));
        }
        let resources = ResourceContext::new_with_equalities(facts.assumptions())
            .unchecked_with_facts((0..size).map(|index| ResourceFact::own(range(index, 0, 6, 4))));
        let state = ExecutionState::new().with_resource_context(resources);
        let goal = separation(range(size + 2, 1, 2, 8), range(1, 0, 1, 8));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                facts
                    .with_selected_held_resource_separation(&goal, &state)
                    .contains(&goal)
            );
        });
        samples.push(work);
    }
    assert!(samples.iter().all(|work| *work > 0));
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "transitive selected ownership visited unrelated inputs: {samples:?}"
    );
}

#[test]
fn exact_partition_known_ignores_unselected_members_and_refuses_two_views() {
    let mut work = Vec::new();
    for count in [4, 16, 64, 256] {
        let owned = cell(0);
        let viewed = cell(1);
        let resources = ResourceContext::new().unchecked_with_facts(
            std::iter::once(ResourceFact::own(owned.clone()))
                .chain(std::iter::once(ResourceFact::View(viewed.clone())))
                .chain((2..count).map(|i| ResourceFact::View(cell(i)))),
        );
        let goal = separation(owned.clone(), viewed.clone());
        let state = ExecutionState::new().with_resource_context(resources.clone());
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            let _guard = crate::kernel::search::FastOperationScope::enter("exact partition known");
            let facts = PureFactStore::default().with_exact_partition_separation(&goal, &state);
            assert!(facts.contains(&goal));
            assert!(resources.proves_exact_partition_separation(&viewed, &owned));
            assert!(!resources.proves_exact_partition_separation(&viewed, &cell(2)));
            assert!(!resources.proves_exact_partition_separation(&owned, &owned));
            assert!(!resources.proves_exact_partition_separation(&owned, &cell(count + 1)));
        });
        work.push(cost);
    }
    assert!(
        work.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "{work:?}"
    );
}

#[test]
fn exact_partition_known_does_not_treat_supported_views_as_independent() {
    let owner = ResourceFact::own(range(0, 0, 2, 4));
    let projected = range(0, 0, 1, 4);
    let resources = ResourceContext::new()
        .unchecked_with_facts([owner.clone()])
        .unchecked_with_supported_facts(&owner, [ResourceFact::View(projected.clone())]);
    assert!(!resources.proves_exact_partition_separation(owner.resource(), &projected));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn separation_carrier_key_ignores_unrelated_facts() {
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut facts = PureFactStore::default();
        for index in 0..size {
            facts = facts.with_fact(separation(cell(index + 10), cell(index + 1000)));
        }
        let held = separation(cell(0), cell(1));
        let goal = separation(alternate_carrier(cell(0)), cell(1));
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            let _guard =
                crate::kernel::search::FastOperationScope::enter("spatial separation lookup");
            let facts = facts.with_fact(held);
            assert!(facts.contains(&goal));
        });
        samples.push(cost);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn partition_spatial_lookup_ignores_unrelated_owners() {
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let resources = ResourceContext::new()
            .unchecked_with_facts((0..size).map(|i| ResourceFact::own(cell(i))));
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                resources.proves_exact_partition_separation(&alternate_carrier(cell(0)), &cell(1))
            );
        });
        samples.push(cost);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "{samples:?}"
    );
}

/// A folded resource beside a field of a held member: the fact names the
/// state, and neither the definitions nor the other owners are scanned.
#[test]
fn held_folded_resource_separation_visits_no_other_owner_or_definition() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        crate::kernel::clear_machine_observation_memo();
        crate::kernel::proof::fact_keys::clear_state_operand_keys();
        let name = |index: u64| format!("folded_{index:04}");
        let folded = |index| Resource::Composite {
            name: name(index),
            arguments: Vec::<crate::kernel::AlgebraicValue>::new().into(),
        };
        let definitions = (0..size)
            .map(|index| {
                CompositeResourceDefinition::new(name(index), vec![], None, false, vec![], vec![])
            })
            .collect::<Vec<_>>();
        let state = ExecutionState::new().with_resource_context(
            ResourceContext::new().unchecked_with_facts((0..size).flat_map(|index| {
                [
                    ResourceFact::own(folded(index)),
                    ResourceFact::own(range(index, 0, 6, 4)),
                ]
            })),
        );
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let described = folded(size - 2).described_in(&definitions, &state.description());
            assert_ne!(described, folded(size - 2));
            let goal = separation(described, range(size - 1, 1, 2, 8));
            assert!(
                PureFactStore::default()
                    .with_selected_held_resource_separation(&goal, &state)
                    .contains(&goal)
            );
        });
        samples.push(work);
    }
    assert!(samples.iter().all(|work| *work > 0));
    // One more probe of the sorted definitions per doubling.
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 4),
        "a folded resource's separation visited unrelated inputs: {samples:?}"
    );
}

/// A cell nothing held covers is refused without trying each name its base
/// is known by.
#[test]
fn a_refused_held_separation_does_not_walk_the_aliases_of_its_base() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        crate::kernel::clear_machine_observation_memo();
        crate::kernel::proof::fact_keys::clear_state_operand_keys();
        let pointer = |index| {
            let Resource::Memory(range) = cell(index) else {
                unreachable!()
            };
            range.base().clone()
        };
        let links = (2..size + 2)
            .map(|index| {
                Proposition::condition_is(
                    StoredConditionTerm::address_equal(&pointer(1), &pointer(index)),
                    true,
                )
            })
            .collect::<Vec<_>>();
        let facts = PureFactStore::from_ordered(&links);
        let folded = Resource::Composite {
            name: "folded".into(),
            arguments: Vec::<crate::kernel::AlgebraicValue>::new().into(),
        };
        let state = ExecutionState::new().with_resource_context(
            ResourceContext::new_with_equalities(facts.assumptions()).unchecked_with_facts([
                ResourceFact::own(folded.clone()),
                ResourceFact::own(range(1, 0, 6, 4)),
            ]),
        );
        let goal = separation(folded, range(1, 7, 8, 4));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                !facts
                    .with_selected_held_resource_separation(&goal, &state)
                    .contains(&goal)
            );
        });
        samples.push(work);
    }
    assert!(samples.iter().all(|work| *work > 0));
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 4),
        "a refused held separation walked the aliases of its base: {samples:?}"
    );
}
