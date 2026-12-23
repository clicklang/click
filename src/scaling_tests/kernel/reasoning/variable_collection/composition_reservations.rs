use super::*;

#[test]
fn composition_reservations_share_subtrees_across_small_facts_and_forks() {
    let owned = |i| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
            Address::symbolic(Variable(i)),
            0,
            4,
        ))
    };
    for size in [16u64, 64, 256] {
        let context = (0..size).fold(ResourceContext::new(), |context, i| {
            context.unchecked_with_fact(owned(i))
        });
        let mut reserved = ReservedStates::default();
        let base = Proposition::ResourceComposition(context.clone());
        let before = crate::persistent::persistent_node_allocations();
        let mut seen = proposition_variables_reserving(&base, &mut reserved);
        assert_eq!(
            crate::persistent::persistent_node_allocations(),
            before,
            "the first composition at size {size} already has an index"
        );
        assert_eq!(seen, crate::kernel::proposition_variables(&base));
        // A small composition can intervene between two statements over
        // the large context. It introduces a binder, not a free variable.
        let small = Proposition::ResourceComposition(
            ResourceContext::new()
                .unchecked_with_fact(ResourceFact::own(Resource::Parameter(Variable(size)))),
        );
        seen.extend(proposition_variables_reserving(&small, &mut reserved));
        assert!(seen.contains(&Variable(size)));
        // Both siblings must reserve the shared new identity independently.
        for sibling in [size + 2, size + 3] {
            let mut fork = reserved.clone();
            let branch = Proposition::ResourceComposition(
                context
                    .clone()
                    .unchecked_with_fact(owned(size + 1))
                    .unchecked_with_fact(ResourceFact::own(Resource::Parameter(Variable(sibling)))),
            );
            COLLECTED_RESOURCE_FACTS.with(|count| count.set(0));
            let mut actual = seen.clone();
            actual.extend(proposition_variables_reserving(&branch, &mut fork));
            let visits = COLLECTED_RESOURCE_FACTS.with(std::cell::Cell::get);
            assert!(
                visits <= 8 * size.ilog2() as usize,
                "{visits} facts at size {size}"
            );
            let mut expected = seen.clone();
            expected.extend(crate::kernel::proposition_variables(&branch));
            assert_eq!(actual, expected);
            assert!(proposition_variables_reserving(&branch, &mut fork).is_empty());
        }
    }
}
