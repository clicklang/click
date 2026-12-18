use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms as roots;

fn word(format: MachineIntegerType, value: u128) -> SpecValue {
    SpecValue::Shared(KernelTerm::written_machine_literal(format, value))
}
fn variable(format: MachineIntegerType, id: u64) -> SpecValue {
    SpecValue::Shared(KernelTerm::variable(
        KernelType::Program(format.program_type()),
        Variable(id),
    ))
}
fn join(
    condition: &(impl Clone + Into<crate::kernel::StoredConditionTerm>),
    left: &SpecValue,
    right: &SpecValue,
) -> SpecValue {
    SpecValue::conditional(
        &Proposition::condition_is(condition.clone(), true),
        left,
        right,
        true,
    )
    .unwrap()
    .unwrap()
}

#[test]
fn retained_raw_bool_join_preserves_the_word_and_uses_a_shared_guard() {
    let _session = VerificationSession::enter();
    let raw = ProgramValue::Bool(crate::kernel::RetainedBool::byte_variable(Variable(
        10993757,
    )));
    let word = SpecValue::Shared(
        KernelTermImport::default().argument(&PureFunctionArgument::from(raw.clone())),
    );
    let guard = KernelTerm::float_classify(
        KernelFloatType::Float32,
        FloatClassification::Zero,
        KernelTerm::float_call(
            KernelFloatType::Float32,
            "raw_bool_join_guard".into(),
            vec![],
        ),
    )
    .unwrap();
    let claim = Proposition::condition_is(
        StoredConditionTerm::from_root(guard.clone()).unwrap(),
        false,
    );
    let equal = SpecValue::conditional(&claim, &word, &raw.clone().into(), true)
        .unwrap()
        .unwrap();
    assert_eq!(equal.shared(), word.shared());
    assert_eq!(equal.into_native(), raw);
    let other = ProgramValue::bool_constant(false);
    let joined = SpecValue::conditional(&claim, &word, &other.clone().into(), true)
        .unwrap()
        .unwrap();
    let KernelTermNode::If { arguments } = joined.shared().unwrap().node() else {
        panic!("expected a shared conditional")
    };
    assert_eq!(arguments[0], guard);
    assert_eq!(arguments[1], KernelTerm::boolean_literal(false));
    assert!(!guard.has_cached_native_argument());
    let ProgramValue::Bool(raw) = raw else {
        unreachable!()
    };
    assert_eq!(arguments[2], raw.truth());
    let expected = joined.shared().unwrap().clone();
    let ProgramValue::Bool(value) = joined.into_native() else {
        panic!("Boolean conditional")
    };
    assert_eq!(value.truth(), expected);
}

#[test]
fn retained_conditional_joins_reuse_the_guard_in_both_polarities() {
    let _session = VerificationSession::enter();
    let format = KernelFloatType::Float64;
    let operand = KernelTerm::float_call(format, "conditional_guard_input".into(), vec![]);
    let guard =
        KernelTerm::float_classify(format, FloatClassification::Zero, operand.clone()).unwrap();
    let condition = Proposition::condition_is(
        StoredConditionTerm::from_root(guard.clone()).unwrap(),
        false,
    );
    let exports = KernelTermExport::float_export_count();
    for ty in [KernelType::Bool, KernelType::Program(ProgramType::Int32)] {
        let left = KernelTerm::variable(ty.clone(), Variable(10993755));
        let right = KernelTerm::variable(ty.clone(), Variable(10993756));
        let negated = Proposition::Not(Box::new(condition.clone()));
        for (proposition, arms) in [(&condition, [&right, &left]), (&negated, [&left, &right])] {
            let modes: &[bool] = if ty == KernelType::Bool {
                &[true]
            } else {
                &[true, false]
            };
            for &retain in modes {
                let value = SpecValue::conditional(
                    proposition,
                    &left.clone().into(),
                    &right.clone().into(),
                    retain,
                )
                .unwrap()
                .unwrap();
                let root = value.shared().unwrap();
                assert_eq!(
                    root.children(),
                    &[guard.clone(), arms[0].clone(), arms[1].clone()]
                );
            }
        }
    }
    assert_eq!(KernelTermExport::float_export_count(), exports);
    assert!(!guard.has_cached_native_argument());
    assert!(!operand.has_cached_native_argument());
}

#[test]
fn conditional_arms_keep_shared_identity_and_native_observations() {
    for format in crate::kernel::machine_integer::FORMATS_32_64 {
        let _session = VerificationSession::enter();
        let x = variable(format, 998100);
        let one = word(format, 1);
        let mut execution = ExecutionBudget::new();
        let left = SpecValue::Shared(
            shared_machine::apply_values(
                Some(MachineBinaryOp::Add),
                &x,
                &one,
                &SpecEvaluation::logical(&mut execution),
            )
            .unwrap()
            .value,
        );
        let right = variable(format, 998101);
        let guard = crate::kernel::StoredConditionTerm::variable(Variable(998102));
        let exports = KernelTermExport::machine_export_count();
        let result = join(&guard, &left, &right);
        let SpecValue::Shared(root) = &result else {
            panic!("retained join")
        };
        let KernelTermNode::If { arguments } = root.node() else {
            panic!("conditional node")
        };
        let SpecValue::Shared(left) = left else {
            unreachable!()
        };
        assert_eq!(
            arguments,
            &[
                guard.kernel_operand(),
                left,
                right.shared().unwrap().clone(),
            ]
        );
        let observation =
            crate::kernel::SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap();
        assert_eq!(
            result.observe(),
            Some(crate::kernel::IntegerTerm::Machine(observation))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let repeated = join(&guard, &result, &result);
        let KernelTermNode::If { arguments } = repeated.shared().unwrap().node() else {
            panic!("conditional with equal arms")
        };
        assert_eq!(&arguments[1..], &[root.clone(), root.clone()]);
    }
}

#[test]
fn opaque_guard_observations_keep_identity_without_exporting_arms() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let guard = |id| {
        StoredConditionTerm::address_equal(
            &Address::symbolic(Variable(id)),
            &Address::symbolic(Variable(998110)),
        )
    };
    let left = variable(format, 998111);
    let right = word(format, 0);
    let exports = KernelTermExport::machine_export_count();
    let first = join(&guard(998112), &left, &right).observe();
    assert_eq!(first, join(&guard(998112), &left, &right).observe());
    assert_ne!(first, join(&guard(998113), &left, &right).observe());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn conditional_join_preserves_mixed_word_rules_and_bool_refusals() {
    let _session = VerificationSession::enter();
    let left = variable(MachineIntegerType::Int32, 998120);
    let right = variable(MachineIntegerType::UInt32, 998121);
    let guard = crate::kernel::StoredConditionTerm::variable(Variable(998122));
    let result = join(&guard, &left, &right);
    assert_eq!(result.program_type(), ProgramType::UInt32);
    let expected = KernelTerm::machine_if_shared(
        MachineIntegerType::UInt32,
        [
            guard.kernel_operand(),
            crate::kernel::test_terms::uint32_var(Variable(998120)),
            crate::kernel::test_terms::uint32_var(Variable(998121)),
        ],
    );
    assert_eq!(result.shared(), Some(&expected));
    let ProgramValue::UInt32(native) = result.into_native() else {
        panic!("uint32 result")
    };
    assert_eq!(native.operand_root(), &expected);
    let boolean = SpecValue::Native(ProgramValue::of_stored_bool(guard.clone()));
    assert!(matches!(
        SpecValue::conditional(
            &Proposition::condition_is(guard, true),
            &boolean,
            &left,
            true
        ),
        Err(ExecutionLimit::MixedBoolArms)
    ));
}

#[test]
fn conditional_evaluation_keeps_guarded_domains_and_ignores_ambient_truth() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new()
        .with_local("x", crate::kernel::test_terms::int32_variable_value(998130));
    let x = || SpecExpression::ProgramExpression(ProgramExpression::Variable("x".into()));
    let condition = SpecProposition::Comparison {
        left: x(),
        operator: ComparisonOperator::GreaterThan,
        right: SpecExpression::value(int32(0)),
    };
    let expression = SpecExpression::If {
        condition: Box::new(condition),
        then_branch: Box::new(SpecExpression::Add(
            Box::new(x()),
            Box::new(SpecExpression::value(int32(1))),
        )),
        else_branch: Box::new(SpecExpression::value(int32(0))),
    };
    let evaluate = |facts: &PureFactContext, disabled| {
        let mut execution = ExecutionBudget::new();
        let mut budget = SpecEvaluation::logical(&mut execution);
        budget.machine_result_production_disabled = disabled;
        evaluate_spec_expression_paths_with_algebraic_bindings_in(
            SpecScope::unbound(&state, None),
            &expression,
            facts,
            &mut budget,
        )
        .unwrap()
        .remove(0)
    };
    let empty = PureFactContext::new();
    let native = evaluate(&empty, true);
    let retained = evaluate(&empty, false);

    assert_eq!(retained.obligations, native.obligations);
    assert!(!retained.obligations.is_empty());
    let condition = StoredConditionTerm::machine_compare(
        MachineIntegerType::Int32,
        CompareRelation::GreaterThan,
        [
            roots::view(&roots::int32_variable(998130)),
            roots::view(&roots::int32_literal(0)),
        ],
    );
    let expected = roots::int32_if(
        &condition,
        roots::int32_add(roots::int32_variable(998130), roots::int32_literal(1)),
        roots::int32_literal(0),
    );
    for result in [&native, &retained] {
        assert_eq!(
            result.value.observe(),
            SpecValue::Shared(expected.clone()).observe()
        );
    }
    for truth in [false, true] {
        assert_eq!(
            retained.value,
            evaluate(
                &empty
                    .clone()
                    .assume_condition_field(condition.clone(), truth),
                false
            )
            .value
        );
    }
}

mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/conditional_tests.rs");
}

#[test]
fn independent_opaque_call_guard_imports_have_the_same_observation() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let guard = roots::conditions::int32_equal(
        roots::click_call("flag", vec![], crate::kernel::DeclaredResultType::int32()),
        roots::int32_literal(1),
    );
    let left = variable(format, 998204);
    let right = word(format, 0);
    let exports = KernelTermExport::machine_export_count();
    let first = join(&guard, &left, &right).observe();
    for _ in 0..8 {
        assert_eq!(first, join(&guard, &left, &right).observe());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn exact_rewrites_keep_opaque_conditional_observation_identity() {
    use crate::kernel::proof::term_rewrite::TermRewrite;
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let guard = StoredConditionTerm::address_equal(
        &Address::symbolic(Variable(998205)),
        &Address::symbolic(Variable(998206)),
    );
    let source = join(&guard, &word(format, 1), &word(format, 0))
        .observe()
        .unwrap();
    let from: SharedIntegerTerm = IntegerTerm::constant(99.into()).into();
    let to: SharedIntegerTerm = IntegerTerm::constant(100.into()).into();
    let mut current = source.clone();
    let exports = KernelTermExport::machine_export_count();
    for _ in 0..8 {
        current = TermRewrite::for_integer_exact(&from, &to).integer(&current);
        assert_eq!(current, source);
    }
    let goal = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::LessEqual
            .condition(IntegerTerm::constant(1.into()), source),
        true,
    );
    let unrelated = Proposition::condition_is(
        crate::kernel::test_terms::root_condition::int32_equal(
            crate::kernel::test_terms::int32_var(Variable(998207)),
            crate::kernel::test_terms::int32_literal(99),
        ),
        true,
    );
    for _ in 0..8 {
        assert!(
            !crate::kernel::proof::equality_rewrite::equality_rewrite_applies(&goal, &unrelated)
        );
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn pointer_comparisons_preserve_written_operands_under_either_guard_fact() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new()
        .with_local("x", crate::kernel::test_terms::int32_variable_value(998130));
    let pointer = |id| Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32Pointer);
    let expr = |id| SpecExpression::value(ProgramValue::Pointer(pointer(id)));
    let choice = SpecExpression::If {
        condition: Box::new(SpecProposition::Comparison {
            left: SpecExpression::ProgramExpression(ProgramExpression::Variable("x".into())),
            operator: ComparisonOperator::GreaterThan,
            right: SpecExpression::value(int32(0)),
        }),
        then_branch: Box::new(SpecExpression::value(int32(0))),
        else_branch: Box::new(expr(998131)),
    };
    let guard = StoredConditionTerm::machine_compare(
        MachineIntegerType::Int32,
        CompareRelation::GreaterThan,
        [
            roots::view(&roots::int32_variable(998130)),
            roots::view(&roots::int32_literal(0)),
        ],
    );
    let other = expr(998132);
    for facts in [
        PureFactContext::new(),
        PureFactContext::new().assume_condition_field(guard.clone(), true),
        PureFactContext::new().assume_condition_field(guard.clone(), false),
    ] {
        for (i, left, right) in [(0, &choice, &other), (1, &other, &choice)] {
            for op in [ComparisonOperator::Equal, ComparisonOperator::NotEqual] {
                let paths = lower_spec_comparison_proposition_at_state_in(
                    SpecScope::unbound(&state, None),
                    left,
                    op,
                    right,
                    false,
                    &facts,
                    &mut SpecEvaluation::logical(&mut ExecutionBudget::new()),
                )
                .unwrap();
                let [path] = paths.as_slice() else {
                    panic!("one structural comparison")
                };
                let Proposition::ConditionIs(test, truth) = &path.proposition else {
                    panic!("comparison")
                };
                assert_eq!(*truth, op == ComparisonOperator::Equal);
                let KernelTermNode::PointerTermEqual { arguments } =
                    test.operand_view().root().node()
                else {
                    panic!("keep equality outside the choice")
                };
                assert_eq!(
                    arguments[1 - i].old_pointer_value(),
                    Some(&ProgramValue::Pointer(pointer(998132)))
                );
                let KernelTermNode::If {
                    arguments: [g, yes, no],
                } = arguments[i].node()
                else {
                    panic!("pointer choice")
                };
                assert_eq!(StoredConditionTerm::from_root(g.clone()).unwrap(), guard);
                assert_eq!(
                    yes.old_pointer_value(),
                    Some(&ProgramValue::Pointer(Pointer::new(
                        Address::null(),
                        ProgramType::Int32Pointer
                    )))
                );
                assert_eq!(
                    no.old_pointer_value(),
                    Some(&ProgramValue::Pointer(pointer(998131)))
                );
            }
        }
    }
}

#[test]
fn undecided_pointer_cases_substitute_full_values_but_never_grant_them() {
    let _session = VerificationSession::enter();
    let ty = ProgramType::Int32Pointer;
    let pointer = |id| Pointer::new(Address::symbolic(Variable(id)), ty);
    let (p, q, r) = (pointer(998140), pointer(998141), pointer(998142));
    let null = Pointer::new(Address::null(), ty);
    let guard = StoredConditionTerm::variable(Variable(998143));
    let root = |p: &Pointer| KernelTerm::shared_pointer_value(p.clone().into_shared());
    let choice = |p: &Pointer| {
        KernelTerm::conditional([guard.kernel_operand(), root(p), root(&null)]).unwrap()
    };
    let comparison =
        |p: &Pointer| StoredConditionTerm::pointer_terms([choice(p), root(&r)]).unwrap();
    let equal = StoredConditionTerm::pointer_equal(&p, &q);
    let alias = StoredConditionTerm::address_equal(p.address(), q.address());
    for value in [false, true] {
        let base = PureFactContext::new().assume_condition_field(comparison(&p), value);
        assert_eq!(base.decide(&guard), None);
        assert_eq!(base.decide(&comparison(&q)), None);
        assert_eq!(
            base.decide(&StoredConditionTerm::pointer_equal(&p, &r)),
            None
        );
        let numeric = base.clone().assume_condition_field(alias.clone(), true);
        assert_eq!(numeric.decide(&comparison(&q)), None);
        for facts in [
            base.clone().assume_condition_field(equal.clone(), true),
            PureFactContext::new()
                .assume_condition_field(equal.clone(), true)
                .assume_condition_field(comparison(&p), value),
        ] {
            assert_eq!(facts.decide(&comparison(&q)), Some(value));
            assert_eq!(
                facts.decide(&StoredConditionTerm::pointer_terms([root(&r), choice(&q)]).unwrap()),
                Some(value)
            );
        }
        assert_eq!(base.decide(&comparison(&q)), None);
    }
}

#[test]
fn pointer_conditional_handoffs_keep_selected_roots_metadata_and_refusals() {
    let _session = VerificationSession::enter();
    let pointer = Pointer::new(
        Address::symbolic(Variable(1026100)),
        ProgramType::Int32Pointer,
    );
    let native = SpecValue::Native(ProgramValue::Pointer(pointer.clone()));
    let shared = native.clone().retain_pointer_result();
    let other_payload = SpecValue::Native(ProgramValue::Pointer(
        pointer.clone().with_declared_object_class(Some(
            crate::kernel::effective_type::CAccessClass::Scalar(
                crate::kernel::effective_type::CScalarClass::Int,
            ),
        )),
    ));
    let condition = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::variable(Variable(1026101)),
        true,
    );
    let distinct = SpecValue::Native(ProgramValue::Pointer(Pointer::new(
        Address::symbolic(Variable(1026102)),
        ProgramType::Int32Pointer,
    )));
    // Logical equality of addresses does not imply identical access metadata.
    for other in [&other_payload, &distinct] {
        let choice = SpecValue::pointer_choice(&condition, &shared, other).unwrap();
        let [_, yes, no] = choice.pointer_arms().expect("preserve both producers");
        assert_eq!(yes, &shared.common_operand());
        assert_eq!(no, &other.common_operand());
        assert_ne!(yes, no);
        assert_eq!(choice.program_type(), ProgramType::Int32Pointer);
    }
    for left in [native.clone(), shared.clone()] {
        for right in [
            other_payload.clone(),
            other_payload.clone().retain_pointer_result(),
        ] {
            let result = SpecValue::conditional(&condition, &left, &right, true)
                .unwrap()
                .unwrap();
            assert!(result.shared().is_some());
            if let Some(root) = left.shared() {
                assert_eq!(result.shared(), Some(root));
            }
            assert_eq!(result.clone().into_native(), native.clone().into_native());
        }
    }
    for retain in [false, true] {
        assert!(
            SpecValue::conditional(&condition, &shared, &distinct, retain)
                .unwrap()
                .is_none()
        );
    }
    for truth in [false, true] {
        let expression = SpecExpression::If {
            condition: Box::new(SpecProposition::Comparison {
                left: SpecExpression::value(int32(0)),
                operator: ComparisonOperator::Equal,
                right: SpecExpression::value(int32(if truth { 0 } else { 1 })),
            }),
            then_branch: Box::new(SpecExpression::value(native.clone().into_native())),
            else_branch: Box::new(SpecExpression::value(distinct.clone().into_native())),
        };
        let mut execution = ExecutionBudget::new();
        let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
            SpecScope::unbound(&ExecutionState::new(), None),
            &expression,
            &PureFactContext::new(),
            &mut SpecEvaluation::logical(&mut execution),
        )
        .unwrap();
        assert_eq!(paths.len(), 1);
        assert!(paths[0].value.shared().is_some());
        assert_eq!(
            paths[0].value.clone().into_native(),
            if truth {
                native.clone().into_native()
            } else {
                distinct.clone().into_native()
            }
        );
    }
}

fn closed_comparison_if(
    then_branch: SpecExpression,
    else_branch: SpecExpression,
    operator: ComparisonOperator,
    truth: bool,
) -> SpecExpression {
    let bound = match operator {
        ComparisonOperator::LessThan => {
            if truth {
                10
            } else {
                8
            }
        }
        ComparisonOperator::Equal => {
            if truth {
                9
            } else {
                8
            }
        }
        ComparisonOperator::NotEqual => {
            if truth {
                8
            } else {
                9
            }
        }
        _ => unreachable!("test guard operator"),
    };
    SpecExpression::If {
        condition: Box::new(SpecProposition::Comparison {
            left: SpecExpression::value(ProgramValue::uint64_literal(9)),
            operator,
            right: SpecExpression::value(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::literal(bound),
            )),
        }),
        then_branch: Box::new(then_branch),
        else_branch: Box::new(else_branch),
    }
}

fn closed_order_if(
    then_branch: SpecExpression,
    else_branch: SpecExpression,
    truth: bool,
) -> SpecExpression {
    closed_comparison_if(
        then_branch,
        else_branch,
        ComparisonOperator::LessThan,
        truth,
    )
}

fn lower_closed_order_if(
    expression: &SpecExpression,
    facts: &PureFactContext,
) -> SpecExpressionPath {
    let state = ExecutionState::new();
    let mut execution = ExecutionBudget::new();
    evaluate_spec_expression_paths_with_algebraic_bindings_in(
        SpecScope::unbound(&state, None),
        expression,
        facts,
        &mut SpecEvaluation::logical(&mut execution),
    )
    .unwrap()
    .remove(0)
}

#[test]
fn closed_order_guard_stays_in_the_lowered_machine_value() {
    let _session = VerificationSession::enter();
    let value = |n| {
        SpecExpression::value(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::literal(n),
        ))
    };
    for truth in [true, false] {
        let path = lower_closed_order_if(
            &closed_order_if(value(9), value(3), truth),
            &PureFactContext::new(),
        );
        let SpecValue::Shared(root) = path.value else {
            panic!("a retained machine value")
        };
        let KernelTermNode::If { arguments } = root.node() else {
            panic!("conditional must remain")
        };
        assert!(matches!(
            arguments[0].node(),
            KernelTermNode::BoolCompare { .. }
        ));
        assert!(path.obligations.is_empty());
    }
}
