use super::super::tests::bound_return_producer;
use super::*;
use crate::kernel::StoredConditionTerm;
use crate::kernel::{OldConditionTerm, OldMachineTerm, Variable};

#[test]
fn return_producer_ignores_unrelated_history_and_facts() {
    for size in [16, 64, 256, 512] {
        let (mut core, _, mut facts) = bound_return_producer();
        for index in 0..size {
            facts = facts.with_fact(Proposition::condition_is(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::Variable(Variable(1000 + index)),
                    OldMachineTerm::constant(0),
                ),
                false,
            ));
        }
        // Open the ordinary goal under its already checked root; later operations
        // must examine only their own delta, independent of root size.
        let producer = core.return_producers.get(&0).unwrap().clone();
        let mut grown = producer;
        grown.context = facts.assumptions().clone();
        grown.base = facts.clone();
        core.return_producers.insert(0, grown);
        let event = CheckedExecutionEvent::Context(Box::new(facts.assumptions().clone()));
        for _ in 0..size {
            core.execution_evidence[0].push(event.clone());
        }
        let ancestor = core.clone();
        let delta = facts.with_fact(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            false,
        ));
        let (((), work), indexed) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                core.retain_return_facts(0, &delta).unwrap();
            })
        });
        assert!(work <= 64, "{size}: {work} work");
        assert!(indexed <= 128, "{size}: {indexed} index work");
        assert!(ancestor.return_producers.get(&0).is_some());

        let producer = core.return_producers.get(&0).unwrap();
        let FunctionOutcome::Return { value, state } = &producer.visible else {
            panic!("expected a return");
        };
        let outcome = super::super::super::OutcomeProofCore {
            publication: Some(producer.publication.clone()),
            identity: producer.outcome.clone(),
            result: value.clone(),
            store_consequences_available: false,
            state: (**state).clone().into(),
            is_exceptional: false,
            effect_facts: ExecutionFacts::new().into(),
        };
        let view = ResourceFact::view_token("observed".into(), Vec::new());
        let after = (**state)
            .clone()
            .with_resource_context(state.resources().clone().unchecked_with_fact(view.clone()));
        let observation = CheckedResourceObservation {
            before_state: (**state).clone(),
            after_state: after,
            definition: None,
        };
        let (((), work), indexed) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                core.retain_return_resource_observation(0, &outcome, &observation, &delta)
                    .unwrap();
            })
        });
        assert!(work <= 64, "{size}: {work} observation work");
        assert!(indexed <= 256, "{size}: {indexed} observation index work");
        let trace = core.return_resource_rewrites.get(&0).unwrap();
        assert!(
            trace
                .retained_state()
                .unwrap()
                .resources()
                .contains_exact_representation(&view)
        );
        assert_eq!(trace.len(), core.execution_evidence[0].len());
    }
}
