use super::*;

#[test]
fn native_spec_conditional_retains_boolean_calls_in_guard_and_arms() {
    let _session = crate::kernel::VerificationSession::enter();
    let calls = ["guard", "first", "second"]
        .map(|name| KernelTerm::fixture_call(KernelType::Bool, name.into(), vec![]));
    let [guard, first, second] = calls
        .each_ref()
        .map(|call| StoredConditionTerm::from_root(call.clone()).unwrap());
    let condition = Proposition::condition_is(guard, false);
    let ProgramValue::Bool(word) = SpecValue::conditional(
        &condition,
        &SpecValue::Native(ProgramValue::of_stored_bool(first)),
        &SpecValue::Native(ProgramValue::of_stored_bool(second)),
        false,
    )
    .unwrap()
    .unwrap()
    .into_native() else {
        panic!("Boolean result")
    };
    let result = word.cast_operand().unwrap().1;
    assert_eq!(
        result.children(),
        &[calls[0].clone(), calls[2].clone(), calls[1].clone()]
    );
    assert!(calls.iter().all(|call| !call.has_cached_native_argument()));
}

#[test]
fn compound_guards_select_exact_values_and_keep_unknowns_undecided() {
    let a = crate::kernel::StoredConditionTerm::variable(Variable(701));
    let b = crate::kernel::StoredConditionTerm::variable(Variable(702));
    for conjunction in [false, true] {
        let left = Box::new(Proposition::condition_is(a.clone(), true));
        let right = Box::new(Proposition::condition_is(b.clone(), false));
        let guard = if conjunction {
            Proposition::And(left, right)
        } else {
            Proposition::Or(left, right)
        };
        let seven = KernelTerm::int32_literal(7);
        let nine = KernelTerm::int32_literal(9);
        let retained = SpecValue::conditional(
            &guard,
            &SpecValue::Shared(seven.clone()),
            &SpecValue::Shared(nine.clone()),
            true,
        )
        .unwrap()
        .unwrap();
        let root = retained.shared().unwrap();
        let KernelTermNode::If { arguments } = root.node() else {
            panic!("int32 conditional")
        };
        assert_eq!(&arguments[1..], &[seven.clone(), nine]);
        let is_seven = crate::kernel::test_terms::root_condition::int32_equal(root.clone(), seven);
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(is_seven.producer_view()),
            None
        );
        for left in [false, true] {
            for right in [false, true] {
                let facts = PureFactContext::new()
                    .assume_proposition(Proposition::condition_is(a.clone(), left))
                    .assume_proposition(Proposition::condition_is(b.clone(), right));
                let expected = if conjunction {
                    left && !right
                } else {
                    left || !right
                };
                assert_eq!(
                    facts.decide_boolean_operand(is_seven.producer_view()),
                    Some(expected)
                );
            }
        }
    }
}

#[test]
fn compound_guard_preserves_shared_predicates_and_written_word_selection() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = KernelFloatType::Float64;
    let guard = |name: &str| {
        let operand = KernelTerm::float_call(format, name.into(), vec![]);
        KernelTerm::float_classify(format, FloatClassification::Zero, operand).unwrap()
    };
    let left = guard("compound_left");
    let right = guard("compound_right");
    let claim = |root: &KernelTerm, truth| {
        Box::new(Proposition::condition_is(
            StoredConditionTerm::from_root(root.clone()).unwrap(),
            truth,
        ))
    };
    let exports = KernelTermExport::float_export_count();
    for conjunction in [true, false] {
        for left_truth in [true, false] {
            for right_truth in [true, false] {
                let a = claim(&left, left_truth);
                let b = claim(&right, right_truth);
                let proposition = if conjunction {
                    Proposition::And(a, b)
                } else {
                    Proposition::Or(a, b)
                };
                let (guard, truth) = conditional_guard(&proposition).unwrap();
                assert!(truth);
                let word = |bit: bool| KernelTerm::int32_literal(u32::from(bit));
                let format = MachineIntegerType::Int32;
                let nested = KernelTerm::machine_if_shared(
                    format,
                    [right.clone(), word(right_truth), word(!right_truth)],
                );
                let shortcut = word(!conjunction);
                let arms = if left_truth == conjunction {
                    [left.clone(), nested, shortcut]
                } else {
                    [left.clone(), shortcut, nested]
                };
                let expected = KernelTerm::boolean_comparison_raw(
                    format,
                    CompareRelation::Equal,
                    [KernelTerm::machine_if_shared(format, arms), word(true)],
                );
                assert_eq!(guard.root(), Some(&expected));
            }
        }
    }
    assert_eq!(KernelTermExport::float_export_count(), exports);
    assert!(!left.has_cached_native_argument());
    assert!(!right.has_cached_native_argument());
}

#[test]
fn algebraic_equality_guard_keeps_its_operands_and_polarity() {
    let _session = crate::kernel::VerificationSession::enter();
    let native = KernelMatch::test_scrutinee(vec![]);
    let left =
        KernelTerm::algebraic_call(native.algebraic_type.clone(), "guard_left".into(), vec![]);
    let right = KernelTermImport::for_exact_field_inputs().algebraic(&native);
    let exports = KernelTermExport::algebraic_export_count();
    for right_term in [
        algebraic_output(right.clone()),
        Term::Algebraic(native.clone().into()),
    ] {
        let claim = Proposition::Not(Box::new(Proposition::Equal(
            algebraic_output(left.clone()),
            right_term,
        )));
        assert!(is_single_normalization_condition(&claim));
        let (guard, expected) = conditional_guard(&claim).unwrap();
        assert!(!expected);
        let KernelTermNode::AlgebraicEqual { arguments } = guard.root().unwrap().node() else {
            panic!("expected algebraic equality")
        };
        assert_eq!(arguments, &[left.clone(), right.clone()]);
    }
    assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    assert!(!left.has_cached_native_argument());
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/compound_conditional_tests.rs");
}
