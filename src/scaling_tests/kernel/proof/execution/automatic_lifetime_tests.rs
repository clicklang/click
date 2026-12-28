// Scaling tests of `src/kernel/proof/execution.rs` (module `automatic_lifetime_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn automatic_lifetime_end_consumes_only_local_construction_ownership() {
    let mut samples = Vec::new();
    for size in [16, 64, 256, 1024] {
        let pointer = SymbolicMemory::local_pointer("selected");
        let owner = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            pointer, 0, 16, 1,
        ));
        let mut resources = ResourceContext::new().unchecked_with_fact(owner.clone());
        for i in 0..size {
            resources = resources
                .unchecked_with_fact(ResourceFact::own_token(format!("unrelated_{i}"), vec![]));
        }
        let state = ExecutionState::new()
            .with_local("selected", int32(0))
            .with_memory(SymbolicMemory::new().with_block("local:selected", 16))
            .with_resource_context(resources);
        let mut core = ExecutionProofCore::at_entry(state.clone(), ExecutionFrontier::default());
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            core.record_automatic_lifetime_end(
                &state,
                &["selected".into()],
                &PureFactContext::new(),
            )
            .unwrap()
        });
        assert!(
            !after
                .resources()
                .satisfies_fact(&owner, &PureFactContext::new())
        );
        assert!(after.resources().satisfies_fact(
            &ResourceFact::own_token("unrelated_0".into(), vec![]),
            &PureFactContext::new()
        ));
        assert!(!after.memory().has_block(&"local:selected".into()));
        let events = core.execution_evidence[0].to_vec();
        let CheckedExecutionEvent::AutomaticLifetimeEnd(end) = &events[0] else {
            unreachable!()
        };
        assert_eq!(
            end.advance_checked(&state, &PureFactContext::new()),
            Some(after.clone())
        );
        let mut forged = end.clone();
        forged.after_state = after.with_resource_context(state.resources().clone());
        assert!(
            forged
                .advance_checked(&state, &PureFactContext::new())
                .is_none()
        );
        samples.push((size, work));
    }
    eprintln!("local construction retirement (N, units): {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 64),
        "{samples:?}"
    );
}

#[test]
fn automatic_lifetime_event_ignores_unrelated_locals_and_checks_exact_states() {
    let samples = [8, 16, 32, 64].map(|size| {
        let mut state = ExecutionState::new()
            .with_local("selected", int32(5))
            .with_memory(SymbolicMemory::new().with_block("local:selected", 4));
        state = crate::kernel::test_terms::own_local_block(state, "local:selected", 4);
        for i in 0..size {
            state = state.with_local(format!("other_{i}"), int32(9));
        }
        let mut core = ExecutionProofCore::at_entry(state.clone(), ExecutionFrontier::default());
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            core.record_automatic_lifetime_end(
                &state,
                &[("selected".to_string()).into()],
                &PureFactContext::new(),
            )
            .unwrap()
        });
        assert!(after.locals().get_native("selected").as_deref().is_none());
        assert!(!after.memory().has_block(&"local:selected".into()));
        assert_eq!(
            after.locals().get_native("other_0").as_deref(),
            Some(&int32(9))
        );
        let events = core.execution_evidence[0].to_vec();
        let CheckedExecutionEvent::AutomaticLifetimeEnd(end) = &events[0] else {
            panic!("missing lifetime evidence")
        };
        assert_eq!(
            end.advance_checked(&state, &PureFactContext::new()),
            Some(after.clone())
        );
        assert!(
            end.advance_checked(&after, &PureFactContext::new())
                .is_none()
        );
        let mut forged = end.clone();
        forged.after_state = state.clone();
        assert!(
            forged
                .advance_checked(&state, &PureFactContext::new())
                .is_none()
        );
        work
    });
    assert!(samples[0] > 0);
    assert!(
        samples
            .iter()
            .enumerate()
            .all(|(i, work)| *work <= samples[0] + i),
        "{samples:?}"
    );
}

/// The owner may be held under another name of the local's address. Finding
/// it visits the local's own equality class, not the other memory held or the
/// other pointer equalities known.
#[test]
fn automatic_lifetime_end_finds_an_owner_named_by_an_equal_pointer_without_a_scan() {
    let samples = [16, 64, 256, 1024].map(|size| {
        let pointer = |id: u64| Address::symbolic(Variable(8_790_000 + id));
        let owner = |id| {
            ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                pointer(id),
                0,
                4,
                1,
            ))
        };
        let equal = |left: &Address, right: &Address| {
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::address_equal(left, right),
                true,
            )
        };
        let (alias, unowned) = (0, 1);
        let mut facts = PureFactContext::new().assume_proposition(equal(
            &pointer(alias),
            &SymbolicMemory::local_pointer("selected"),
        ));
        let mut resources = ResourceContext::new().unchecked_with_fact(owner(alias));
        for i in 1..=size {
            resources = resources.unchecked_with_fact(owner(2 * i));
            facts = facts.assume_proposition(equal(&pointer(2 * i), &pointer(2 * i + 1)));
        }
        let state = ExecutionState::new()
            .with_local("selected", int32(0))
            .with_memory(SymbolicMemory::new().with_block("local:selected", 4))
            .with_resource_context(resources);
        assert!(!state.resources().satisfies_fact(&owner(unowned), &facts));
        let mut core = ExecutionProofCore::at_entry(state.clone(), ExecutionFrontier::default());
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            core.record_automatic_lifetime_end(&state, &["selected".into()], &facts)
                .unwrap()
        });
        assert!(!after.resources().satisfies_fact(&owner(alias), &facts));
        assert!(after.resources().satisfies_fact(&owner(2), &facts));
        (size, work)
    });
    eprintln!("aliased local retirement (N, units): {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 64),
        "{samples:?}"
    );
}
