// Scaling tests of `src/surface/proof/proof_object/fixed_state_steps.rs` (module `outcome_case_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn nested_case_partition_reuses_decisions_without_relowering_or_forking() {
    for size in [4, 8, 16, 32] {
        let conditions = (0..size)
            .map(|index| SyntaxProposition::PredicateCall {
                name: format!("case_{index}"),
                arguments: Vec::new().into(),
            })
            .collect::<Vec<_>>();
        let steps = nested_splits(&conditions, false);
        let mut decisions = ExecutionBranchDecisions::default();
        // Execution can record inner C decisions before an enclosing
        // proof case is joined. Lookup must not depend on history order.
        for condition in conditions.iter().rev() {
            decisions.push(ExecutionBranchDecision {
                disjunction_arm: None,
                fingerprint: std::sync::OnceLock::new(),
                condition: condition.clone(),
                value: false,
            });
        }
        let outcome_evidence = OutcomeEvidence {
            departure_tactics: None,
            terminal_statement_case: None,
            checked_leaf_facts: None,
            loop_return: None,
            call_routes: Vec::new(),
            branch_decisions: decisions,
            surface_propositions: SurfacePropositionMap::default(),
            recorded_states: RecordedStates::default(),
            generated_load_bindings: PersistentMap::default(),
            match_arms: PersistentMap::default(),
            case_obligations: PersistentMap::default(),
            checked_haves: PersistentMap::default(),
        };
        let root = PureFactStore::default();
        let mut leaves = 0;
        let (fork, work) = crate::instrumentation::measure_deterministic_work(|| {
            partition_outcome_cases(
                &mut OutcomePartitioner {
                    join_root: None,
                    joining: false,
                    base: 0,
                    leaves: vec![],
                    pending_interfaces: Default::default(),
                    coverage: Default::default(),
                    prepare: &|_, _, _, _, _| unreachable!(),
                    lower: &|_, _, _| panic!("a recorded case must not be lowered again"),
                    match_cases: &|_, _, _, _| unreachable!("the partition has no `match`"),
                    prove: &|_, _, _, _, _| unreachable!("recorded decisions need no proof"),
                    emit: &mut |facts, outcome_evidence, _| {
                        assert!(facts.is_empty(), "no invented case facts");
                        assert_eq!(outcome_evidence.branch_decisions.iter().count(), size);
                        leaves += 1;
                    },
                },
                outcome_cursor(&steps, None),
                &root,
                &root,
                &mut Vec::new(),
                outcome_evidence,
            )
            .unwrap()
        });
        assert!(matches!(fork.evidence, OutcomeEvidenceFork::Keep));
        assert_eq!(leaves, 1, "only the checked false path is retained");
        assert!(
            work <= size * 128,
            "linear case work at size {size}: {work}"
        );
    }
}

#[test]
fn branch_decision_lookup_does_not_scan_history_and_refuses_conflicts() {
    let selected = SyntaxProposition::PredicateCall {
        name: "selected".to_string(),
        arguments: Vec::new().into(),
    };
    let mut previous_work = None;
    for size in [8, 32, 128, 512] {
        let mut decisions = ExecutionBranchDecisions::default();
        decisions.push(ExecutionBranchDecision {
            disjunction_arm: None,
            fingerprint: std::sync::OnceLock::new(),
            condition: selected.clone(),
            value: false,
        });
        for index in 0..size {
            decisions.push(ExecutionBranchDecision {
                disjunction_arm: None,
                fingerprint: std::sync::OnceLock::new(),
                condition: SyntaxProposition::PredicateCall {
                    name: format!("unrelated_{index}"),
                    arguments: Vec::new().into(),
                },
                value: true,
            });
        }
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            decisions.value(&selected).unwrap()
        });
        assert_eq!(value, Some(false));
        if let Some(previous) = previous_work {
            assert!(
                work <= previous * 2,
                "lookup grew with history: {previous} -> {work}"
            );
        }
        previous_work = Some(work);
        decisions.push(ExecutionBranchDecision {
            disjunction_arm: None,
            fingerprint: std::sync::OnceLock::new(),
            condition: selected.clone(),
            value: true,
        });
        assert!(decisions.value(&selected).is_err());
    }
}

#[test]
fn flat_haves_before_a_case_use_linear_work_and_constant_traversal_stack() {
    for size in [32, 128, 512] {
        let have = ProofHave {
            name: None,
            proposition: SyntaxProposition::PredicateCall {
                name: "proved".into(),
                arguments: vec![].into(),
            },
            proof: SourceProof::Default,
        };
        let source = DeferredPostExecutionTactic {
            lexical_bindings: None,
            reads_deferred_binding: false,
            tactic_index: 0,
            source_index: 0,
            tactic: PostExecutionTactic::Have(have),
        };
        let mut steps = (0..size)
            .map(|source_index| DeferredPostExecutionTactic {
                source_index,
                ..source.clone()
            })
            .collect::<Vec<_>>();
        let condition = SyntaxProposition::PredicateCall {
            name: "selected".into(),
            arguments: vec![].into(),
        };
        let mut split = nested_splits(std::slice::from_ref(&condition), true)
            .pop()
            .unwrap();
        split.source_index = size;
        steps.push(split);
        let mut decisions = ExecutionBranchDecisions::default();
        decisions.push(ExecutionBranchDecision {
            disjunction_arm: None,
            fingerprint: std::sync::OnceLock::new(),
            condition,
            value: true,
        });
        let outcome_evidence = OutcomeEvidence {
            departure_tactics: None,
            terminal_statement_case: None,
            checked_leaf_facts: None,
            loop_return: None,
            call_routes: vec![],
            branch_decisions: decisions,
            match_arms: PersistentMap::default(),
            case_obligations: PersistentMap::default(),
            checked_haves: PersistentMap::default(),
            surface_propositions: SurfacePropositionMap::default(),
            recorded_states: RecordedStates::default(),
            generated_load_bindings: PersistentMap::default(),
        };
        let root = PureFactStore::default();
        let calls = std::cell::Cell::new(0);
        let mut leaves = 0;
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            partition_outcome_cases(
                &mut OutcomePartitioner {
                    join_root: None,
                    joining: false,
                    base: 0,
                    leaves: vec![],
                    pending_interfaces: Default::default(),
                    coverage: Default::default(),
                    prepare: &|_, _, _, _, _| unreachable!(),
                    lower: &|_, _, _| unreachable!(),
                    match_cases: &|_, _, _, _| unreachable!(),
                    prove: &|_, written, _, _, _| {
                        assert!(written.is_some());
                        calls.set(calls.get() + 1);
                        Ok((
                            Proposition::condition_is(
                                crate::kernel::StoredConditionTerm::constant(true),
                                true,
                            ),
                            ProofCertificate::from_steps(vec![]).unwrap(),
                            None,
                        ))
                    },
                    emit: &mut |facts, outcome_evidence, _| {
                        assert_eq!(facts.len(), size);
                        assert!(outcome_evidence.checked_haves.get(&(size - 1)).is_some());
                        leaves += 1;
                    },
                },
                outcome_cursor(&steps, None),
                &root,
                &root,
                &mut vec![],
                outcome_evidence,
            )
            .unwrap();
        });
        assert_eq!(calls.get(), size);
        assert_eq!(leaves, 1);
        assert!(work <= size * 256, "linear prefix work at {size}: {work}");
    }
}
