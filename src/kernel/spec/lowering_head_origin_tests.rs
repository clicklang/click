use super::*;

/// A bound occurrence of the binder with this variable. The Surface
/// resolves every bound occurrence to the binder's variable; the kernel
/// never binds a quantifier by its source spelling.
fn bound(variable: Variable) -> SpecExpression {
    SpecExpression::value(crate::kernel::int32(
        crate::kernel::StoredMachineTerm::variable(
            crate::kernel::MachineIntegerType::Int32,
            variable,
        ),
    ))
}

fn positive(expression: SpecExpression) -> SpecProposition {
    SpecProposition::Comparison {
        left: expression,
        operator: ComparisonOperator::GreaterThan,
        right: SpecExpression::value(int32(0)),
    }
}

fn universal(body: SpecProposition) -> SpecProposition {
    SpecProposition::ForAllInt32 {
        name: "k".to_string().into(),
        variable: Variable(41),
        written_range: false,
        body: Box::new(body),
    }
}

fn introductions(proposition: &SpecProposition) -> LoweringIntroductions {
    let (_, _, _, introductions) =
        crate::kernel::program_lower_spec_proposition_at_state_with_head_origins(
            &ExecutionState::new(),
            proposition,
            None,
            &PureFactContext::new(),
        )
        .expect("the test proposition lowers on one path");
    introductions
}

#[test]
fn inequality_lowering_records_its_negation() {
    let algebraic = |index| SpecAlgebraicExpression {
        algebraic_type: AlgebraicType::parameter("T".into()),
        node: SpecAlgebraicExpressionNode::Variable(Variable(index)),
    };
    let sequence =
        |value| SpecSequenceExpression::Literal(vec![SpecExpression::value(int32(value))]);
    for equal in [false, true] {
        for source in [
            SpecProposition::AlgebraicComparison {
                left: algebraic(1),
                equal,
                right: algebraic(2),
            },
            SpecProposition::SequenceComparison {
                left: sequence(1),
                equal,
                right: sequence(2),
            },
        ] {
            let (goal, _, _, recorded) =
                crate::kernel::program_lower_spec_proposition_at_state_with_head_origins(
                    &ExecutionState::new(),
                    &source,
                    None,
                    &PureFactContext::new(),
                )
                .unwrap();
            assert_eq!(matches!(goal, Proposition::Not(_)), !equal);
            assert_eq!(
                recorded,
                if equal {
                    vec![]
                } else {
                    vec![LoweringIntroduction::ComparisonNegation]
                },
                "{source:?}"
            );
        }
    }
}

#[test]
fn comparing_an_algebraic_equality_to_a_bool_records_its_actual_head() {
    let algebraic = |index| SpecAlgebraicExpression {
        algebraic_type: AlgebraicType::parameter("T".into()),
        node: SpecAlgebraicExpressionNode::Variable(Variable(index)),
    };
    let boolean = |value| SpecExpression::value(ProgramValue::bool_constant(value));
    let equality = SpecExpression::If {
        condition: Box::new(SpecProposition::AlgebraicComparison {
            left: algebraic(1),
            equal: true,
            right: algebraic(2),
        }),
        then_branch: Box::new(boolean(true)),
        else_branch: Box::new(boolean(false)),
    };
    for truth in [false, true] {
        for (left, right) in [
            (equality.clone(), boolean(truth)),
            (boolean(truth), equality.clone()),
        ] {
            for operator in [ComparisonOperator::Equal, ComparisonOperator::NotEqual] {
                let source = SpecProposition::Comparison {
                    left: left.clone(),
                    operator,
                    right: right.clone(),
                };
                let (goal, _, _, recorded) =
                    crate::kernel::program_lower_spec_proposition_at_state_with_head_origins(
                        &ExecutionState::new(),
                        &source,
                        None,
                        &PureFactContext::new(),
                    )
                    .unwrap();
                let negative = truth != (operator == ComparisonOperator::Equal);
                assert_eq!(matches!(goal, Proposition::Not(_)), negative);
                if negative {
                    assert_eq!(recorded, [LoweringIntroduction::ComparisonNegation]);
                } else {
                    assert!(recorded.is_empty());
                }
            }
        }
    }
}

#[test]
fn a_written_universal_over_a_written_implication_records_both() {
    let recorded = introductions(&universal(SpecProposition::Implies(
        Box::new(positive(bound(Variable(41)))),
        Box::new(positive(bound(Variable(41)))),
    )));

    assert_eq!(
        recorded,
        vec![
            LoweringIntroduction::WrittenUniversal {
                name: "k".to_string().into(),
                variable: Variable(41),
                pointer: false,
                integer: false,
                range: false,
            },
            LoweringIntroduction::WrittenImplication,
        ]
    );
}

#[test]
fn arithmetic_debts_do_not_insert_an_introduction_before_the_written_implication() {
    // The overflow requirement is separate from the written implication.
    let incremented = || {
        SpecExpression::Add(
            Box::new(bound(Variable(41))),
            Box::new(SpecExpression::value(int32(1))),
        )
    };
    let recorded = introductions(&universal(SpecProposition::Implies(
        Box::new(positive(incremented())),
        Box::new(positive(incremented())),
    )));

    assert_eq!(
        recorded,
        vec![
            LoweringIntroduction::WrittenUniversal {
                name: "k".to_string().into(),
                variable: Variable(41),
                pointer: false,
                integer: false,
                range: false,
            },
            LoweringIntroduction::WrittenImplication,
        ]
    );
}

fn existential(body: SpecProposition) -> SpecProposition {
    SpecProposition::ExistsInt32 {
        name: "len".to_string().into(),
        variable: Variable(41),
        body: Box::new(body),
    }
}

/// A definedness guard for an expression over an existentially bound
/// name belongs under the binder that binds it. Hoisting it leaves the
/// bound variable free in the guard and bound in the body, which is a
/// proposition no Surface proof can state or introduce.
#[test]
fn a_definedness_guard_under_an_existential_stays_under_its_binder() {
    let incremented = SpecExpression::Add(
        Box::new(bound(Variable(41))),
        Box::new(SpecExpression::value(int32(1))),
    );
    let (goal, facts, obligations, recorded) =
        crate::kernel::program_lower_spec_proposition_at_state_with_head_origins(
            &ExecutionState::new(),
            &existential(positive(incremented)),
            None,
            &PureFactContext::new(),
        )
        .expect("the existential lowers on one path");

    let Proposition::Exists { var, body, .. } = &goal else {
        panic!("the lowered goal is an existential, got {goal:?}");
    };
    assert!(var.is_bound());
    let overflows = Proposition::signed_arithmetic_domain_views(
        crate::kernel::MachineIntegerType::Int32,
        crate::kernel::MachineBinaryOp::Add,
        (&crate::kernel::test_terms::int32_var(**var)).into(),
        (&crate::kernel::test_terms::int32_literal(1)).into(),
    );
    // A guard restricts an existential's witness, so it is a conjunct of
    // the quantified body, not an antecedent: an implication would make
    // the claim vacuously true of every witness the guard excludes.
    let Proposition::And(guard, _) = body.as_ref() else {
        panic!("the guard is the head conjunct of the quantified body, got {body:?}");
    };
    assert_eq!(guard.as_ref(), &overflows);

    // Nothing the lowering published beside the goal may mention the
    // bound variable, and every obligation must rebind it itself.
    assert!(
        facts.is_empty(),
        "the binder's path facts escaped: {facts:?}"
    );
    for obligation in &obligations {
        let Proposition::Exists { var, .. } = obligation else {
            panic!("an obligation escaped its binder: {obligation:?}");
        };
        assert!(var.is_bound());
    }

    // The head chain describes what an introduction reaches first. The
    // guard is not there, so the chain must not claim it is.
    assert_eq!(recorded, Vec::new());
}

#[test]
fn an_integer_existential_does_not_expose_nested_introductions_at_its_head() {
    let body = SpecProposition::ForAllInt32 {
        name: "k".to_string().into(),
        variable: Variable(42),
        written_range: false,
        body: Box::new(positive(bound(Variable(42)))),
    };
    let proposition = SpecProposition::ExistsInteger {
        name: "z".to_string().into(),
        variable: Variable(43),
        body: Box::new(body),
    };

    let (_, _, _, recorded) =
        crate::kernel::program_lower_spec_proposition_at_state_with_head_origins(
            &ExecutionState::new(),
            &proposition,
            None,
            &PureFactContext::new(),
        )
        .expect("the nested quantified proposition lowers on one path");

    // The `witness`/`obtain` step must consume the existential before any
    // introduction below its body becomes reachable.
    assert!(
        recorded.is_empty(),
        "unexpected existential head chain: {recorded:?}"
    );
}

#[test]
fn native_existential_conversion_obligations_share_the_claim_witness() {
    let _session = crate::kernel::VerificationSession::enter();
    let k = Variable(41);
    let narrowed = SpecExpression::IntegerToMachine {
        value: Box::new(SpecIntegerExpression::FromMachine(Box::new(bound(k)))),
        destination: MachineIntegerType::UInt8,
    };
    let claim = existential(SpecProposition::Comparison {
        left: narrowed,
        operator: ComparisonOperator::Equal,
        right: SpecExpression::value(crate::kernel::uint8(255u32)),
    });
    let (goal, _, obligations, _) =
        crate::kernel::program_lower_spec_proposition_with_checked_obligations(
            &ExecutionState::new(),
            &claim,
            None,
            &PureFactContext::new(),
            &PureFactContext::new(),
        )
        .expect("one existential");
    assert!(
        obligations.is_empty(),
        "a separate existential can choose a different witness: {obligations:?}"
    );
    let Proposition::Exists { body, .. } = goal else {
        panic!("existential claim");
    };
    assert!(matches!(*body, Proposition::And(_, _)), "{body:?}");
}
