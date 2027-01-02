// Scaling coverage for the views that joined paths still have in common.
use super::*;

#[test]
fn paths_keep_their_common_views_without_visiting_shared_resources() {
    let range = |index: u64| {
        crate::kernel::test_terms::int32_literal_range(
            Address::symbolic(Variable(8_391_000 + index)),
            0,
            1,
        )
    };
    let owner = |index: u64| {
        ResourceFact::own(Resource::Token {
            name: format!("owner-{index}"),
            arguments: vec![].into(),
        })
    };
    let with_view = |resources: ResourceContext, index: u64| {
        let occurrence = resources.owned_occurrences_for_fact(&owner(index))[0];
        resources.unchecked_with_supported_facts_from_occurrence_with_memory(
            occurrence,
            &owner(index),
            [ResourceFact::view_memory(range(index))],
            &SymbolicMemory::new(),
        )
    };
    let mut costs = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut shared = ResourceContext::new();
        for index in 0..size {
            shared = with_view(shared.unchecked_with_fact(owner(index)), index);
        }
        for index in [1000, 1001, 1002] {
            shared = shared.unchecked_with_fact(owner(index));
        }
        // Both paths hold view 1000, each made by itself, and one more alone.
        let mut left = with_view(with_view(shared.clone(), 1000), 1001);
        let mut right = with_view(with_view(shared, 1002), 1000);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            ResourceContext::keep_common_memory_support(&mut [&mut left, &mut right]);
        });
        costs.push(work);
        for path in [&left, &right] {
            let holds = |index| {
                path.contains_exact_representation(&ResourceFact::view_memory(range(index)))
            };
            assert!(holds(0) && holds(size - 1) && holds(1000));
            assert!(!holds(1001) && !holds(1002));
            assert!(path.contains_exact_representation(&owner(1001)));
        }
    }
    assert!(costs[0] > 0);
    // The difference of two persistent maps grows with their depth.
    assert!(costs[3] <= costs[0] * 2 + 16, "{costs:?}");
}
