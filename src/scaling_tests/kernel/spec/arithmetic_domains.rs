// `defined(...)` keeps C's nonzero divisor; a specification quotient owes none.
use crate::kernel::test_terms::{
    int32_literal, int32_literal_value, int32_var, root_condition, uint32_literal,
};
fn division_paths(context: &PureFactContext) -> Vec<ExpressionPath> {
    apply_spec_arithmetic_with(
        crate::kernel::MachineBinaryOp::Divide,
        SpecDivision::CDefined,
        crate::kernel::test_terms::uint32_value(crate::kernel::test_terms::uint32_literal(7)),
        crate::kernel::test_terms::uint32_value(crate::kernel::test_terms::uint32_var(Variable(
            690_000,
        ))),
        ExecutionFacts::default(),
        Vec::new(),
        context,
        apply_program_divide,
    )
}

fn value_path(paths: Vec<ExpressionPath>) -> Option<ExpressionPath> {
    paths
        .into_iter()
        .find(|path| matches!(path.outcome, ExpressionOutcome::Value(_)))
}

#[test]
fn impossible_arithmetic_keeps_its_term_without_scanning_the_parent() {
    let zero = crate::kernel::test_terms::root_condition::uint32_equal(
        crate::kernel::test_terms::int32_var(Variable(690_000)),
        crate::kernel::test_terms::uint32_literal(0),
    );
    let mut samples = Vec::new();
    for size in [32u64, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let expected = value_path(division_paths(&PureFactContext::new()))
            .unwrap()
            .outcome;
        let mut base = PureFactContext::new();
        for index in 0..size {
            base = base.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_less_than(
                    crate::kernel::test_terms::int32_var(Variable(691_000 + index)),
                    crate::kernel::test_terms::int32_literal(1000),
                ),
                true,
            );
        }
        let parent = base.clone().assume_condition_field(zero.clone(), true);
        let nonzero = base.assume_condition_field(zero.clone(), false);
        let impossible = parent.clone().assume_condition_field(zero.clone(), false);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                let undefined = value_path(division_paths(&parent)).unwrap();
                assert_eq!(undefined.outcome, expected);
                assert_eq!(undefined.obligations.len(), 1);
                assert!(!parent.proves_exact(undefined.obligations[0].proposition()));
                assert_eq!(
                    value_path(division_paths(&nonzero)).unwrap().outcome,
                    expected
                );
                let unreachable = value_path(division_paths(&impossible))
                    .expect("an impossible symbolic division retains its term");
                assert_eq!(unreachable.outcome, expected);
                assert!(unreachable.facts.is_empty());
                assert_eq!(unreachable.obligations.len(), 1);
                assert!(
                    impossible.contains_assumed_exact(&Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::constant(false),
                        true
                    ))
                );
            }
        });
        samples.push((size, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 16),
        "arithmetic domain work: {samples:?}"
    );
}

#[test]
fn native_existential_domains_scale_with_claims_not_ambient_facts() {
    fn work(claims: u64, unrelated: u64) -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let mut context = PureFactContext::new();
        for i in 0..unrelated {
            context = context.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_less_than(
                    crate::kernel::test_terms::int32_var(Variable(695_000 + i)),
                    crate::kernel::test_terms::int32_literal(1000),
                ),
                true,
            );
        }
        let claim = |i| {
            let value =
                SpecExpression::value(crate::kernel::test_terms::int32_variable_value(694_000 + i));
            SpecProposition::ExistsInt32 {
                name: "k".into(),
                variable: Variable(694_000 + i),
                body: Box::new(SpecProposition::Comparison {
                    left: SpecExpression::IntegerToMachine {
                        value: Box::new(SpecIntegerExpression::FromMachine(Box::new(value))),
                        destination: MachineIntegerType::UInt8,
                    },
                    operator: ComparisonOperator::Equal,
                    right: SpecExpression::value(crate::kernel::uint8(255u32)),
                }),
            }
        };
        let proposition = (0..claims)
            .map(claim)
            .reduce(|left, right| SpecProposition::And(Box::new(left), Box::new(right)))
            .unwrap();
        let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::program_lower_spec_proposition_with_checked_obligations(
                &ExecutionState::new(),
                &proposition,
                None,
                &context,
                &context,
            )
            .unwrap()
        });
        assert!(lowered.2.is_empty(), "witness debts escaped their binders");
        work
    }
    let selected: Vec<_> = [4, 16, 64, 256].map(|n| work(n, 0)).into();
    for pair in selected.windows(2) {
        assert!(pair[1] <= pair[0] * 5 + 256, "claims: {selected:?}");
    }
    let ambient: Vec<_> = [0, 16, 64, 256].map(|n| work(4, n)).into();
    assert!(
        ambient.iter().all(|n| *n <= ambient[0] + 64),
        "ambient facts: {ambient:?}"
    );
}

#[test]
fn structural_signed_addition_keeps_its_debt_independent_of_ambient_facts() {
    fn sample(claims: u64, related: u64, unrelated: u64) -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(696_000));
        let mut context = PureFactContext::new();
        for i in 0..related {
            context = context.assume_condition_field(
                StoredConditionTerm::signed_less_than(variable.clone(), (1000 + i as u32).into()),
                true,
            );
        }
        for i in 0..unrelated {
            context = context.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_less_than(
                    crate::kernel::test_terms::int32_var(Variable(697_000 + i)),
                    crate::kernel::test_terms::int32_literal(1000),
                ),
                true,
            );
        }
        let overflow =
            StoredConditionTerm::signed_add_overflows(&variable, &OldMachineTerm::constant(1));
        context = context.assume_condition_field(overflow.clone(), false);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..claims {
                let paths = apply_spec_arithmetic(
                    crate::kernel::MachineBinaryOp::Add,
                    int32(variable.clone()),
                    int32(1u32),
                    ExecutionFacts::default(),
                    Vec::new(),
                    &context,
                    |left, right, facts, obligations, context| {
                        apply_program_add(
                            &ExecutionState::new(),
                            left,
                            right,
                            None,
                            None,
                            facts,
                            obligations,
                            context,
                        )
                    },
                );
                assert_eq!(paths.len(), 1);
                assert_eq!(
                    paths[0].outcome,
                    ExpressionOutcome::Value(int32(OldMachineTerm::add(
                        variable.clone(),
                        1u32.into()
                    ),))
                );
                assert!(paths[0].facts.is_empty());
                assert_eq!(paths[0].obligations.len(), 1);
                assert_eq!(
                    paths[0].obligations[0].proposition(),
                    &Proposition::signed_arithmetic_domain_views(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::MachineBinaryOp::Add,
                        (&variable).into(),
                        (&crate::kernel::test_terms::int32_literal(1)).into(),
                    )
                );
            }
        });
        work
    }
    let base = sample(4, 4, 4);
    for size in [4, 16, 64, 256] {
        assert!(sample(4, size, 4) <= base + 16);
        assert!(sample(4, 4, size) <= base + 16);
        assert!(sample(size, 4, 4) <= (base + 16) * size as usize / 4);
    }
}

#[test]
fn logical_shift_shape_and_work_ignore_ambient_count_facts() {
    let count = OldMachineTerm::var(Variable(696_000));
    let invalid = StoredConditionTerm::uint64_greater_equal(
        count.clone(),
        OldMachineTerm::uint64_constant(32),
    );
    let lower = |context: &PureFactContext| {
        apply_spec_arithmetic(
            crate::kernel::MachineBinaryOp::ShiftRight,
            crate::kernel::test_terms::uint32_value(crate::kernel::test_terms::uint32_var(
                Variable(696_001),
            )),
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(count.clone())),
            ExecutionFacts::default(),
            Vec::new(),
            context,
            apply_program_shift_right,
        )
    };
    let expected = lower(&PureFactContext::new());
    assert_eq!(expected.len(), 1);
    assert_eq!(expected[0].obligations.len(), 1);
    let mut samples = Vec::new();
    for size in [32, 128, 512] {
        let mut base = PureFactContext::new();
        for i in 0..size {
            base = base.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_less_than(
                    crate::kernel::test_terms::int32_var(Variable(697_000 + i)),
                    crate::kernel::test_terms::int32_literal(1000),
                ),
                true,
            );
        }
        let defined = base.clone().assume_condition_field(invalid.clone(), false);
        let undefined = base.assume_condition_field(invalid.clone(), true);
        let contradictory = undefined
            .clone()
            .assume_condition_field(invalid.clone(), false);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for context in [&defined, &undefined, &contradictory] {
                let actual = lower(context);
                assert_eq!(actual.len(), 1);
                assert_eq!(actual[0].outcome, expected[0].outcome);
                assert_eq!(actual[0].obligations.len(), 1);
                assert_eq!(
                    actual[0].obligations[0].proposition(),
                    expected[0].obligations[0].proposition()
                );
                assert!(actual[0].facts.is_empty());
            }
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn wide_logical_product_keeps_operands_when_equalities_grow() {
    let operand = OldMachineTerm::var(Variable(698_000));
    let lower = |context: &PureFactContext| {
        apply_spec_arithmetic(
            crate::kernel::MachineBinaryOp::Multiply,
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(698_001)),
            ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
                operand.clone(),
            )),
            ExecutionFacts::default(),
            Vec::new(),
            context,
            apply_program_multiply,
        )
    };
    let expected = lower(&PureFactContext::new());
    assert_eq!(expected.len(), 1);
    assert_eq!(expected[0].obligations.len(), 1);
    let mut samples = Vec::new();
    for size in [32, 128, 512] {
        let mut context = PureFactContext::new();
        for i in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::int64_equal(
                    OldMachineTerm::var(Variable(699_000 + i)),
                    OldMachineTerm::int64_constant(i as i64),
                ),
                true,
            );
        }
        context = context.assume_condition_field(
            StoredConditionTerm::int64_equal(operand.clone(), OldMachineTerm::int64_constant(0)),
            true,
        );
        let (actual, work) = crate::instrumentation::measure_deterministic_work(|| lower(&context));
        assert_eq!(actual.len(), 1);
        assert_eq!(actual[0].outcome, expected[0].outcome);
        assert_eq!(actual[0].obligations.len(), 1);
        assert!(actual[0].facts.is_empty());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "{samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn complete_arithmetic_domain_checks_ignore_related_alias_stars() {
    for established in [false, true] {
        let mut costs = Vec::new();
        for size in [0, 1, 2, 128, 512] {
            let _session = crate::kernel::VerificationSession::enter();
            let value = OldMachineTerm::var(Variable(780_000 + size * 4));
            let mut context = PureFactContext::new();
            for i in 0..size {
                context = context.assume_condition_field(
                    StoredConditionTerm::int32_equal(
                        value.clone(),
                        OldMachineTerm::var(Variable(790_000 + i)),
                    ),
                    true,
                );
            }
            if established {
                context = context.assume_condition_field(
                    StoredConditionTerm::signed_less_than(
                        value.clone(),
                        OldMachineTerm::constant(i32::MAX as u32),
                    ),
                    true,
                );
            }
            let domain = Proposition::signed_arithmetic_domain_views(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Add,
                (&value).into(),
                (&crate::kernel::test_terms::int32_literal(1)).into(),
            );
            let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
                context.settles_exactly(&domain)
            });
            assert_eq!(proved, established);
            costs.push(work);
        }
        // Empty, singleton, and star-shaped alias classes use different
        // fixed lookup paths. Growing a star must add no work to this check.
        assert!(
            costs[2..].iter().all(|work| *work == costs[2]),
            "established={established}: {costs:?}"
        );
    }
}

// Observing a plain int32 value has one path with no restriction, so its
// domain holds outright and is no requirement. A retained requirement of
// `true` is never stated, and checking it built the stated-proposition
// index over every ambient fact.
#[test]
fn an_unrestricted_integer_observation_owes_no_domain_over_ambient_facts() {
    fn sample(unrelated: u64) -> (usize, usize) {
        let _session = crate::kernel::VerificationSession::enter();
        let mut context = PureFactContext::new();
        for i in 0..unrelated {
            context = context.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_less_than(
                    crate::kernel::test_terms::int32_var(Variable(698_100 + i)),
                    crate::kernel::test_terms::int32_literal(1000),
                ),
                true,
            );
        }
        let context = context.retaining_argument_obligations();
        let observed = SpecIntegerExpression::FromMachine(Box::new(SpecExpression::value(
            crate::kernel::test_terms::int32_variable_value(698_000),
        )));
        let paths = evaluate_spec_integer_expression_paths_in(
            SpecScope::unbound(&ExecutionState::new(), None),
            &observed,
            &context,
            &mut SpecEvaluation::logical(&mut ExecutionBudget::default()),
        )
        .unwrap();
        let obligations = paths
            .iter()
            .flat_map(|path| path.obligations.iter())
            .collect::<Vec<_>>();
        let before = crate::persistent::persistent_node_allocations();
        for obligation in &obligations {
            assert!(ProofObligation::evaluation_requirement_is_established(
                &context,
                obligation.proposition()
            ));
        }
        (
            obligations.len(),
            crate::persistent::persistent_node_allocations() - before,
        )
    }
    let samples = [16, 64, 256, 1024].map(sample);
    assert!(
        samples
            .iter()
            .all(|(_, allocations)| *allocations <= samples[0].1 + 16),
        "checking the observation's requirements: {samples:?}"
    );
}
