// Scaling tests of `src/kernel/search/proposition_search.rs` (module
// `atomic_reduction_tests`): repeated selected-premise reduction work.
use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn repeated_atomic_reduction_does_not_rebuild_its_selected_facts() {
    let mut samples = Vec::new();
    for size in [8usize, 16, 32, 64] {
        let (context, goal, id) = selection(size, Variable(785_003));
        with_solve_atomic_reduction_cache(|| {
            let (first, first_work) =
                crate::instrumentation::measure_deterministic_work(|| reduce(&context, &goal, id));
            let (again, repeated_work) =
                crate::instrumentation::measure_deterministic_work(|| reduce(&context, &goal, id));
            assert_eq!(first.0.pure_facts(), again.0.pure_facts());
            assert!(
                first
                    .0
                    .selected_for_test()
                    .proves_atomic_for_derivation_with_id(&goal, true)
                    .0
                    .is_some()
            );
            assert!(first_work > repeated_work);
            assert!(repeated_work <= 4, "{size}: {repeated_work}");
            samples.push((size, first_work, repeated_work));
        });
    }
    eprintln!("(facts, initial reduction, repeated reduction): {samples:?}");
}

#[test]
fn repeated_unsigned_and_integer_reductions_reuse_selected_evidence() {
    let value = roots::uint64_var(Variable(786_001));
    let wide_guard = Proposition::condition_is(
        roots::conditions::uint64_less_than(roots::uint64_literal(0), value.clone()),
        true,
    );
    let wide_goal = Proposition::condition_is(
        roots::conditions::uint64_less_than(
            roots::uint64_binary(
                crate::kernel::MachineBinaryOp::Subtract,
                value.clone(),
                roots::uint64_literal(1),
            ),
            value.clone(),
        ),
        true,
    );
    let integer = |index: u64| IntegerTerm::var(Variable(786_100 + index));
    let le = |left: IntegerTerm, right: IntegerTerm| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.condition(left, right),
            true,
        )
    };
    let eq = |left: IntegerTerm, right: IntegerTerm| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(left.into(), right.into()),
            true,
        )
    };
    let cases = [
        (
            vec![
                wide_guard,
                Proposition::condition_is(
                    roots::conditions::uint64_less_equal(
                        value.clone(),
                        roots::uint64_literal(1000),
                    ),
                    true,
                ),
            ],
            wide_goal,
            Term::Bitvector32(roots::stored(roots::int32_variable(786_001))),
        ),
        (
            vec![le(integer(0), integer(1))],
            le(integer(0), integer(1)),
            Term::Integer(integer(0).into()),
        ),
        (
            vec![eq(integer(0), integer(1))],
            eq(integer(0), integer(1)),
            Term::Integer(integer(0).into()),
        ),
    ];
    for (case, (required, goal, argument)) in cases.into_iter().enumerate() {
        for size in [8, 16, 32, 64] {
            let mut context = required
                .iter()
                .cloned()
                .fold(PureFactContext::new(), |context, premise| {
                    context.assume_proposition(premise)
                });
            for index in 0..size {
                context = context.assume_proposition(Proposition::Predicate {
                    name: format!("connected_scalar_{index}"),
                    arguments: vec![argument.clone()],
                });
            }
            let (evidence, id) = context
                .selected_for_test()
                .proves_atomic_for_derivation_with_id(&goal, true);
            let evidence = evidence
                .unwrap_or_else(|| panic!("scalar case {case} must have a valid selected proof"));
            with_solve_atomic_reduction_cache(|| {
                let first = reduce_solve_atomic_premises(
                    &goal,
                    true,
                    (context.clone(), id, evidence.clone()),
                )
                .unwrap();
                let (again, work) = crate::instrumentation::measure_deterministic_work(|| {
                    reduce_solve_atomic_premises(
                        &goal,
                        true,
                        (context.clone(), id, evidence.clone()),
                    )
                    .unwrap()
                });
                assert_eq!(first.0.pure_facts(), again.0.pure_facts());
                assert!(
                    work <= 4,
                    "{size} selected scalar facts: {work} repeated work"
                );
                let premises = RetainedPremises::from_context(&again.0);
                let retained = premises.named().to_vec();
                assert!(!retained.is_empty());
                assert!(retained.iter().all(|premise| required.contains(premise)));
                let derivation = proposition_derivation(
                    &goal,
                    PropositionDerivationRule::ContextualAtomic {
                        premises,
                        premises_id: again.1,
                        extended_rules: true,
                        evidence: again.2,
                    },
                );
                assert!(derivation.check(&context));
                for missing in &retained {
                    let without = required
                        .iter()
                        .filter(|premise| *premise != missing)
                        .cloned()
                        .fold(PureFactContext::new(), PureFactContext::assume_proposition);
                    assert!(!derivation.check(&without));
                }
            });
        }
    }
}

#[test]
fn repeated_connected_trials_share_indexes_and_check_each_goal() {
    for size in [8, 16, 32, 64] {
        let (context, goal, _) = selection(size, Variable(785_003));
        let unrelated = StoredConditionTerm::variable(Variable(785_011));
        let source = context.assume_condition_field(unrelated.clone(), true);
        let (conditions, propositions, _, _) =
            connected_atomic_premises(&source, &goal, &[], true, false, false).unwrap();
        assert_eq!(propositions.len(), size);
        let trial = || connected_context(&source, &conditions, &propositions);
        with_solve_atomic_reduction_cache(|| {
            let (initial, first_work) = crate::instrumentation::measure_deterministic_work(trial);
            let scalar = connected_context(&source, &conditions, &[]);
            let (again, repeated) = crate::instrumentation::measure_deterministic_work(trial);
            assert!(again.holds_the_facts_of(&initial));
            assert!(scalar.holds_the_facts_of(&connected_context(&source, &conditions, &[])));
            assert!(repeated < first_work);
            assert!(
                repeated <= size + conditions.len() + 8,
                "{size} premises charged {repeated}"
            );
            let proves = |query| {
                again
                    .selected_for_test()
                    .proves_atomic_for_derivation_with_id(query, true)
                    .0
                    .is_some()
            };
            assert!(proves(&goal));
            assert!(!proves(&Proposition::condition_is(unrelated.clone(), true)));
        });
    }
}
