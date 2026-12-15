use crate::kernel::test_terms as roots;
// Scaling tests of `src/kernel/eval/statements/unsigned_switch_tests.rs`:
// dispatch costs explicit cases, independently of unrelated and alias facts.
// Preparing a case guard leaves the selector and its match arms unexported at every depth.

fn returns_int32(value: &crate::kernel::StoredExecutionValue, expected: u32) -> bool {
    use crate::kernel::WrittenMachineLeaf;
    value.program_type() == ProgramType::Int32
        && matches!(
            value.written_machine_leaf(),
            Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, bits))
                if bits == u128::from(expected)
        )
}

#[test]
fn unsigned_switch_dispatch_does_not_scan_unrelated_or_alias_facts() {
    for aliases in [false, true] {
        for selected in [0u32, u32::MAX] {
            let mut costs = Vec::new();
            for size in [0, 32, 128] {
                let _session = crate::kernel::VerificationSession::enter();
                let selector = roots::uint32_var(Variable(996_001));
                let mut facts = PureFactContext::new().assume_condition_field(
                    roots::conditions::uint32_equal(
                        selector.clone(),
                        roots::uint32_literal(selected),
                    ),
                    true,
                );
                for index in 0..size {
                    facts = facts.assume_condition_field(
                        roots::conditions::uint32_equal(
                            roots::uint32_var(Variable(997_000 + index)),
                            if aliases {
                                selector.clone()
                            } else {
                                roots::uint32_literal(index as u32)
                            },
                        ),
                        true,
                    );
                }
                let cases = vec![returning_case(Some(0), 1), returning_case(None, 2)];
                let (outcome, work) = crate::instrumentation::measure_deterministic_work(|| {
                    dispatch(roots::uint32_value(selector), cases, &facts)
                });
                assert!(matches!(outcome,
                    StatementOutcome::Return { value, .. }
                        if returns_int32(&value, if selected == 0 { 1 } else { 2 })));
                costs.push(work);
            }
            assert!(
                costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 64),
                "aliases={aliases}, selected={selected}: {costs:?}"
            );
        }
    }
}

#[test]
fn unsigned_switch_dispatch_work_tracks_explicit_cases() {
    let mut costs = Vec::new();
    for count in [4u32, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut cases = (0..count)
            .map(|value| returning_case(Some(value), 0))
            .collect::<Vec<_>>();
        cases.push(returning_case(None, 777));
        let facts = PureFactContext::new();
        let (outcome, work) = crate::instrumentation::measure_deterministic_work(|| {
            dispatch(
                crate::kernel::test_terms::uint32_value(crate::kernel::test_terms::uint32_literal(
                    u32::MAX,
                )),
                cases,
                &facts,
            )
        });
        assert!(matches!(outcome,
            StatementOutcome::Return { value, .. }
                if returns_int32(&value, 777)));
        costs.push((count, work));
    }
    let (_, base) = costs[0];
    assert!(
        base > 0
            && costs
                .iter()
                .all(|(count, work)| *work <= base * *count as usize / 4 * 2),
        "{costs:?}"
    );
}

#[test]
fn switch_match_reaches_case_comparison_without_export() {
    use crate::kernel::{
        KernelMatch, KernelMatchArm, KernelTermExport, KernelTermImport, MachineUnaryOp,
    };

    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        for depth in [1, 4, 16] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = KernelType::Program(format.program_type());
            let scrutinee =
                KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
            let mut body = KernelTerm::variable(ty.clone(), Variable(996_015));
            for _ in 0..depth {
                body = KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, body);
            }
            let selector = KernelMatch::new(
                ty,
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![],
                        binding_names: BindingNames::default(),
                    },
                    body,
                )],
            )
            .unwrap()
            .into_term();
            let expression = ProgramExpression::value(ExecutionValue::Shared(selector.clone()));
            let state = ExecutionState::new();
            let assumptions = PureFactContext::new();
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let selected = SwitchSelector::evaluate_paths(
                &state,
                &expression,
                &assumptions,
                &mut ExecutionBudget::for_new_execution(),
            )
            .unwrap()
            .next()
            .unwrap();
            let ExpressionOutcome::Value(Some(selected)) = selected.outcome else {
                panic!("promoted selector")
            };
            let guard = selected.case_condition(u32::MAX);
            let (actual_format, CompareRelation::Equal, operands) =
                guard.producer_view().comparison().unwrap()
            else {
                panic!("case equality")
            };
            assert_eq!(actual_format, format);
            assert!(matches!(operands[0], MachineOperandView::Shared(root) if root == &selector));
            assert_eq!(operands[1].written_word32(), Some(u32::MAX));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);

            // A separately supplied written guard can decide or warm the same
            // case without ever asking the query to build its written operands.
            let label = 7u32;
            let query = selected.case_condition(label);
            // TODO(M5-delete): a distinct written match requires a compound slot.
            // WrittenMatchDeclaration has no typed constructor outside compound.rs.
            let mut written_body = OldMachineTerm::var(Variable(996_015));
            for _ in 0..depth {
                written_body =
                    OldMachineTerm::written_unary(format, MachineUnaryOp::BitwiseNot, written_body);
            }
            let native = OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
                arms: vec![crate::kernel::AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: BindingNames::default(),
                    body: written_body,
                }],
            };
            let written = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [
                    KernelTerm::written_machine_operand(format, &native),
                    KernelTerm::written_machine_literal(format, u128::from(label)),
                ],
            ))
            .unwrap();
            assert_ne!(query.root(), written.root());
            use std::hash::BuildHasher;
            let hashes = std::hash::RandomState::new();
            let written_hash = hashes.hash_one(&written);
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(hashes.hash_one(&query), written_hash);
            assert!(query.matches_written_field(&written));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(query.root().unwrap().cached_predicate_operands().is_none());
            let written_key = crate::kernel::assumptions::condition_match_key(&written).unwrap();
            let before = KernelMatch::scalar_output_count();
            assert!(crate::kernel::assumptions::condition_match_key(&query) == Some(written_key));
            assert_eq!(KernelMatch::scalar_output_count(), before);
            for expected in [true, false] {
                let context =
                    PureFactContext::new().assume_condition_field(written.clone(), expected);
                let before = KernelMatch::scalar_output_count();
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(
                    context.decide_boolean_operand(query.producer_view()),
                    Some(expected)
                );
                assert_eq!(KernelMatch::scalar_output_count(), before);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(query.root().unwrap().cached_predicate_operands().is_none());
            }
            assert_eq!(
                assumptions.decide_boolean_operand(written.producer_view()),
                None
            );
            let before = KernelMatch::scalar_output_count();
            assert_eq!(
                assumptions.decide_boolean_operand(query.producer_view()),
                None
            );
            assert_eq!(KernelMatch::scalar_output_count(), before);
            assert!(query.root().unwrap().cached_predicate_operands().is_none());

            let cold_guard = selected.case_condition(8);
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            assert_eq!(
                assumptions.decide_boolean_operand(cold_guard.producer_view()),
                None
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
            assert!(
                cold_guard
                    .root()
                    .unwrap()
                    .cached_predicate_operands()
                    .is_none()
            );

            let statement = crate::kernel::program_switch(
                expression,
                vec![returning_case(Some(u32::MAX), 1), returning_case(None, 0)],
            );
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let paths = execute_execution_statement_paths(
                &state,
                &statement,
                &assumptions,
                ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
                &mut ExecutionBudget::for_new_execution(),
            )
            .unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
            assert!(guard.root().unwrap().cached_predicate_operands().is_none());
            assert_eq!(paths.len(), 2);
            let mut outcomes = Vec::new();
            for path in paths {
                let truth = path
                    .facts
                    .iter()
                    .find_map(|fact| {
                        let Proposition::ConditionIs(condition, truth) = fact.proposition() else {
                            return None;
                        };
                        (guard.root() == condition.root()).then_some(*truth)
                    })
                    .expect("the case guard on both paths");
                assert!(
                    matches!(path.outcome, StatementOutcome::Return { value, .. }
                    if returns_int32(&value, u32::from(truth)))
                );
                outcomes.push(truth);
            }
            outcomes.sort_unstable();
            assert_eq!(outcomes, [false, true]);
        }
    }
}

#[test]
fn a_symbolic_switch_match_with_an_unrelated_premise_reaches_both_paths() {
    assert_unresolved_switch_match_stays_retained(|| {
        crate::kernel::KernelMatch::test_scrutinee(vec![])
    });
}

#[test]
fn a_switch_match_on_an_opaque_algebraic_call_reaches_both_paths_without_export() {
    use crate::kernel::{AlgebraicTermNode, KernelMatch};

    let mut scrutinee = KernelMatch::test_scrutinee(vec![]);
    scrutinee.node = AlgebraicTermNode::PureFunctionApplication {
        name: "opaque_switch_scrutinee".into(),
        arguments: Vec::new(),
    };
    assert_unresolved_switch_match_stays_retained(|| scrutinee);
}

#[test]
fn a_switch_match_on_an_unresolved_algebraic_read_reaches_both_paths_without_export() {
    use crate::kernel::{AlgebraicTermNode, KernelMatch};

    assert_unresolved_switch_match_stays_retained(|| {
        let mut scrutinee = KernelMatch::test_scrutinee(vec![]);
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        scrutinee.node = AlgebraicTermNode::MemoryLoad {
            point,
            pointer: Box::new(Address::symbolic(Variable(996_036))),
        };
        scrutinee
    });
}

#[test]
fn a_switch_match_on_a_known_constructor_selects_its_written_payload() {
    use crate::kernel::{
        AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, KernelMatch, KernelMatchArm,
        KernelTermExport, KernelTermImport,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let ty = KernelType::Program(ProgramType::Int32);
    let mut stored =
        KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
    stored.node = AlgebraicTermNode::Constructor {
        variant: "Arm".into(),
        fields: vec![AlgebraicValue::Program(roots::int32_literal_value(7))],
    };
    let cell = Address::symbolic(Variable(996_037));
    let state = ExecutionState::new().begin_function_entry_memory();
    let memory = state.memory().clone().store(
        cell.clone(),
        ProgramValue::Parameter(Box::new(stored.clone())),
    );
    let state = state.with_memory(memory);
    let point = state.program_point().for_exact_read();
    let mut scrutinee = stored.clone();
    scrutinee.node = AlgebraicTermNode::MemoryLoad {
        point,
        pointer: Box::new(cell),
    };
    for (state, scrutinee) in [(state, scrutinee), (ExecutionState::new(), stored)] {
        let binding = KernelTerm::variable(ty.clone(), Variable(996_038));
        let matched = KernelMatch::new(
            ty.clone(),
            KernelTermImport::default().algebraic(&scrutinee),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![binding.clone()],
                    binding_names: Default::default(),
                },
                binding,
            )],
        )
        .unwrap()
        .into_term();
        let statement = crate::kernel::program_switch(
            ProgramExpression::value(ExecutionValue::Shared(matched)),
            vec![returning_case(Some(7), 1), returning_case(None, 0)],
        );
        let exports = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let paths = execute_execution_statement_paths(
            &state,
            &statement,
            &PureFactContext::new(),
            ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
            &mut ExecutionBudget::for_new_execution(),
        )
        .unwrap();
        assert!(matches!(&paths[..], [path] if
            matches!(&path.outcome, StatementOutcome::Return { value, .. }
                if returns_int32(value, 1))));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }
}

#[test]
fn a_switch_match_on_a_symbolic_algebraic_conditional_keeps_both_paths_cold() {
    use crate::kernel::{AlgebraicTermNode, KernelMatch};

    let mut scrutinee = KernelMatch::test_scrutinee(vec![]);
    let then_term = scrutinee.clone();
    let mut else_term = scrutinee.clone();
    else_term.node = AlgebraicTermNode::Variable(Variable(996_039));
    scrutinee.node = AlgebraicTermNode::If {
        condition: StoredConditionTerm::variable(Variable(996_040)),
        then_term: Box::new(then_term),
        else_term: Box::new(else_term),
    };
    assert_unresolved_switch_match_stays_retained(|| scrutinee);
}

#[test]
fn a_switch_match_on_a_symbolic_algebraic_match_keeps_both_paths_cold() {
    use crate::kernel::{AlgebraicResultMatchArm, AlgebraicTermNode, KernelMatch};

    let mut scrutinee = KernelMatch::test_scrutinee(vec![]);
    let inner_scrutinee = scrutinee.clone();
    let mut body = scrutinee.clone();
    body.node = AlgebraicTermNode::Variable(Variable(996_041));
    scrutinee.node = AlgebraicTermNode::Match {
        scrutinee: Box::new(inner_scrutinee),
        arms: vec![AlgebraicResultMatchArm {
            variant: "Arm".into(),
            bindings: vec![],
            body,
            binding_names: Default::default(),
        }],
    };
    assert_unresolved_switch_match_stays_retained(|| scrutinee);
}

fn assert_unresolved_switch_match_stays_retained(
    scrutinee: impl FnOnce() -> crate::kernel::AlgebraicTerm,
) {
    assert_unresolved_switch_match_at_format(scrutinee, MachineIntegerType::Int32, 7);
}

#[test]
fn a_symbolic_unsigned_switch_match_retains_a_bound_above_the_sign_bit() {
    assert_unresolved_switch_match_at_format(
        || crate::kernel::KernelMatch::test_scrutinee(vec![]),
        MachineIntegerType::UInt32,
        0x8000_0007,
    );
}

/// `scrutinee` is built inside the session the check runs in: a read in it
/// names a point of that session.
fn assert_unresolved_switch_match_at_format(
    scrutinee: impl FnOnce() -> crate::kernel::AlgebraicTerm,
    format: MachineIntegerType,
    label: u32,
) {
    use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport, KernelTermImport};

    let _session = crate::kernel::VerificationSession::enter();
    let ty = KernelType::Program(format.program_type());
    let scrutinee = KernelTermImport::default().algebraic(&scrutinee());
    let matched = KernelMatch::new(
        ty.clone(),
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
            },
            KernelTerm::variable(ty, Variable(996_028)),
        )],
    )
    .unwrap()
    .into_term();
    let statement = crate::kernel::program_switch(
        ProgramExpression::value(ExecutionValue::Shared(matched.clone())),
        vec![returning_case(Some(label), 1), returning_case(None, 0)],
    );
    let assumptions = PureFactContext::new().assume_condition_field(
        crate::kernel::test_terms::root_condition::int32_equal(
            crate::kernel::test_terms::int32_var(Variable(996_029)),
            crate::kernel::test_terms::int32_literal(17),
        ),
        true,
    );
    let exports = KernelTermExport::machine_export_count();
    let outputs = KernelMatch::scalar_output_count();
    let paths = execute_execution_statement_paths(
        &ExecutionState::new(),
        &statement,
        &assumptions,
        ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
        &mut ExecutionBudget::for_new_execution(),
    )
    .unwrap();
    assert_eq!(paths.len(), 2);
    for expected in [0, 1] {
        assert!(paths.iter().any(|path| {
            matches!(&path.outcome, StatementOutcome::Return { value, .. }
                if returns_int32(value, expected))
        }));
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(KernelMatch::scalar_output_count(), outputs);

    let upper = KernelTerm::written_machine_literal(format, label.into());
    let operands = [&matched, &upper].map(MachineOperandView::Shared);
    for (relation, operands, truth) in [
        (CompareRelation::LessThan, operands, true),
        (
            CompareRelation::LessEqual,
            [operands[1], operands[0]],
            false,
        ),
    ] {
        let order = StoredConditionTerm::machine_compare_views(format, relation, operands);
        let limited = assumptions.clone().assume_condition_field(order, truth);
        let paths = execute_execution_statement_paths(
            &ExecutionState::new(),
            &statement,
            &limited,
            ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
            &mut ExecutionBudget::for_new_execution(),
        )
        .unwrap();
        assert!(matches!(&paths[..], [path] if
            matches!(&path.outcome, StatementOutcome::Return { value, .. }
                if returns_int32(value, 0))));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), outputs);
    }
}
