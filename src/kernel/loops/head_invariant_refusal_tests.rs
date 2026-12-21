use super::*;

fn nonnegative_i() -> SpecProposition {
    SpecProposition::Comparison {
        left: SpecExpression::value(crate::kernel::test_terms::int32_literal_value(0)),
        operator: ComparisonOperator::LessEqual,
        right: SpecExpression::ProgramExpression(crate::kernel::program_expression::variable("i")),
    }
}

fn check(proposition: SpecProposition) -> LoopInvariantCheck {
    LoopInvariantCheck::new(proposition, None, None)
}

/// A loop head that cannot assume its invariants names the first declaration
/// that left it no context, by position, rather than only `false == true`.
#[test]
fn head_refusal_names_the_invariant_that_contradicts_the_ones_before_it() {
    let state =
        ExecutionState::new().with_local("i", crate::kernel::test_terms::int32_variable_value(7));
    let checks = [
        check(nonnegative_i()),
        check(SpecProposition::Not(Box::new(nonnegative_i()))),
    ];
    let (contexts, refusal) = assume_invariant_checks_explained(
        &state,
        &state,
        &checks,
        &IntegerTerm::var(Variable(9_999)),
        &PureFactContext::new(),
        &ExecutionFacts::new(),
        &[],
        &mut ExecutionBudget::default(),
    )
    .expect("lowering stays within budget");
    assert!(contexts.is_empty());
    let refusal = refusal.expect("the empty head names its cause");
    assert_eq!(refusal.declaration, 1);
    assert_eq!(
        refusal.describe(),
        "the loop head cannot assume invariant 2: assuming it contradicts the invariants \
         before it and the facts the loop keeps"
    );

    let (contexts, refusal) = assume_invariant_checks_explained(
        &state,
        &state,
        &checks[..1],
        &IntegerTerm::var(Variable(9_999)),
        &PureFactContext::new(),
        &ExecutionFacts::new(),
        &[],
        &mut ExecutionBudget::default(),
    )
    .expect("lowering stays within budget");
    assert_eq!(contexts.len(), 1);
    assert!(refusal.is_none());
}

#[test]
fn head_keeps_duplicate_declarations_and_the_callers_prefix() {
    let state =
        ExecutionState::new().with_local("i", crate::kernel::test_terms::int32_variable_value(7));
    let checks = [check(nonnegative_i()), check(nonnegative_i())];
    let known = crate::kernel::spec::lower_assumed_interface_proposition(
        &state,
        checks[0].proposition(),
        Some(&state),
        &PureFactContext::new(),
        &mut ExecutionBudget::default(),
    )
    .unwrap()
    .pop()
    .unwrap()
    .proposition;
    let base = PureFactContext::new().assume_proposition(known.clone());
    let obligations = [
        ProofObligation::new(known.clone()),
        ProofObligation::verification_condition(known.clone()),
    ];
    for supplied in [false, true] {
        let mut prefix = ExecutionFacts::new();
        if supplied {
            prefix.push(ExecutionPureFact::certified(known.clone()));
        }
        let contexts = assume_invariant_checks(
            &state,
            &state,
            &checks,
            &IntegerTerm::var(Variable(9_999)),
            &base,
            &prefix,
            &obligations,
            &mut ExecutionBudget::default(),
        )
        .unwrap();
        let [(facts, kept, declarations)] = contexts.as_slice() else {
            panic!("one reading");
        };
        assert_eq!(kept.as_slice(), obligations.as_slice());
        assert!(kept[0].is_assumable() && !kept[1].is_assumable());
        assert!(declarations.iter().eq([&known, &known]));
        // Retain the pass count and just one copy of the declared bound.
        assert_eq!(facts.len(), 2);
        let bound = &facts[usize::from(!supplied)];
        assert_eq!(bound.proposition(), &known);
        assert_eq!(bound.is_certified(), supplied);
    }
}
