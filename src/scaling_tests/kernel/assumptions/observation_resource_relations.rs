use super::*;

#[test]
fn resource_relation_comparison_keys_visit_only_selected_arguments() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut work = Vec::new();
    for size in [8usize, 16, 32, 64] {
        let resource = Resource::Composite {
            name: "selected".into(),
            arguments: (0..size)
                .map(|i| {
                    AlgebraicValue::Program(ProgramValue::Int32(OldMachineTerm::Variable(
                        Variable(3_219_400 + i as u64),
                    )))
                })
                .collect(),
        };
        let goal = Proposition::ResourceContains {
            parent: Box::new(resource),
            child: Box::new(Resource::Emp),
        };
        let (_, cost) =
            crate::instrumentation::measure_deterministic_work(|| PropositionKey::new(&goal));
        work.push(cost);
    }
    assert!(work[0] > 0);
    for pair in work.windows(2) {
        assert!(pair[1] > pair[0]);
        assert!(pair[1] <= pair[0] * 3, "selected arguments: {work:?}");
    }
}

#[test]
fn deep_logical_comparison_keys_visit_each_selected_node_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut costs = Vec::new();
    for depth in [32, 64, 128, 256, 512] {
        let mut proposition = Proposition::ResourceContains {
            parent: Box::new(Resource::Emp),
            child: Box::new(Resource::Emp),
        };
        for _ in 0..depth {
            proposition = Proposition::Implies(
                Box::new(Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(true),
                    true,
                )),
                Box::new(proposition),
            );
        }
        let (key, cost) = crate::instrumentation::measure_deterministic_work(|| {
            PropositionKey::for_source(&proposition).expect("resource leaf is admitted")
        });
        assert_eq!(key, PropositionKey::new(&proposition));
        costs.push(cost);
    }
    assert!(costs[0] > 0);
    for pair in costs.windows(2) {
        assert!(
            pair[1] > pair[0] && pair[1] <= 2 * pair[0],
            "selected nodes: {costs:?}"
        );
    }
}
