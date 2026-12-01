fn equality() -> StoredConditionTerm {
    StoredConditionTerm::int32_equal(
        OldMachineTerm::Variable(Variable(680_000)),
        OldMachineTerm::Variable(Variable(680_001)),
    )
}

#[test]
fn opposite_assumption_closes_only_its_branch_and_survives_reconstruction() {
    let goal = Proposition::Predicate {
        name: "unrelated_goal".into(),
        arguments: vec![],
    };
    for condition in [
        equality(),
        crate::kernel::StoredConditionTerm::variable(Variable(680_002)),
        StoredConditionTerm::constant(false),
    ] {
        for first in [false, true] {
            let parent = PureFactContext::new()
                .assume_proposition(Proposition::condition_is(condition.clone(), first));
            let child = parent
                .clone()
                .assume_proposition(Proposition::condition_is(condition.clone(), !first));
            assert!(
                child.is_inconsistent(),
                "lost contradiction: {condition:?}, {first}"
            );
            assert!(child.proves_without_prop_facts(&goal));
            assert!(
                child
                    .condition_facts
                    .shares_root_with(&parent.condition_facts)
            );
            let proof = crate::kernel::search::ProofSearch::derive_proposition(&(child), &goal)
                .expect("explosion proof");
            assert!(proof.check(&child));
            assert_eq!(parent.condition_facts.stored_value(&condition), Some(first));
            if condition.operand_view().constant().is_none() {
                assert!(!parent.is_inconsistent());
                assert!(!parent.proves_without_prop_facts(&goal));
                assert!(!proof.check(&parent));
            }
            let rebuilt = child
                .pure_facts()
                .into_iter()
                .fold(PureFactContext::new(), |context, fact| {
                    context.assume_proposition(fact)
                });
            assert!(rebuilt.is_inconsistent());
            assert!(rebuilt.proves_without_prop_facts(&goal));
            assert!(!child.restricted_to_facts(&[], &[]).is_inconsistent());
        }
    }
}

#[test]
fn contradictory_branch_creation_does_not_rebuild_ambient_indexes() {
    let mut samples = Vec::new();
    for size in [32u64, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut parent = PureFactContext::new().assume_condition_field(equality(), true);
        for index in 0..size {
            parent = parent.assume_condition_field(
                StoredConditionTerm::signed_less_than(
                    OldMachineTerm::Variable(Variable(681_000 + index)),
                    OldMachineTerm::constant(1000),
                ),
                true,
            );
        }
        assert!(!parent.is_inconsistent());
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                let child = parent.clone().assume_condition_field(equality(), false);
                std::hint::black_box(child.is_inconsistent());
            }
        });
        samples.push((size, work));
    }
    eprintln!("contradictory branch work: {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 16),
        "ambient rebuild: {samples:?}"
    );
}
