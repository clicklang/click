use super::*;

/// A genuinely unannotated loop without a checked rule must retain the
/// evaluator's unrolling bound, even though rule dispatch checks all loops.
#[test]
fn unannotated_loop_without_rule_keeps_unrolling_bound() {
    let statement = program_while(
        crate::kernel::program_expression::int32_literal(1),
        Vec::new(),
        ProgramStatement::Skip,
    );
    let mut budget = ExecutionBudget::default().with_loop_unrolls(0);
    let (execution, rule) =
        prove_symbolic_execution_statement_verification_paths_with_environment_and_loop_rule_using_budget(
            ExecutionState::new(),
            statement,
            PureFactContext::new(),
            ExecutionEnvironment::new(),
            ExecutionSemantics::APPLY_VERIFIED_RULES,
            &mut budget,
        );
    assert_eq!(execution.limit, Some(ExecutionLimit::LoopUnrolls));
    assert!(rule.is_none());
}

#[test]
fn loop_guard_reads_symbolic_machine_match_without_legacy_output() {
    use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport, KernelTermImport};

    let _session = crate::kernel::VerificationSession::enter();
    let ty = KernelType::Program(ProgramType::Int32);
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let matched = KernelMatch::fixture(
        ty.clone(),
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
            },
            KernelTerm::variable(ty, Variable(996_032)),
        )],
    )
    .unwrap()
    .into_term();
    let condition = ProgramExpression::value(ExecutionValue::Shared(matched.clone()));
    let state = ExecutionState::new();
    let unknown = PureFactContext::new();
    let zero = KernelTerm::machine_word(MachineIntegerType::Int32, 0);
    let comparison = StoredConditionTerm::machine_compare_views(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [
            MachineOperandView::Shared(&matched),
            MachineOperandView::Shared(&zero),
        ],
    );
    let exports = KernelTermExport::machine_export_count();
    let arms = KernelMatch::scalar_output_count();
    assert_eq!(
        loop_condition_feasibility(&state, &condition, &unknown).unwrap(),
        LoopConditionFeasibility::Both,
    );
    let branches = assume_condition_branches_at_state(
        &state,
        &condition,
        &unknown,
        &ExecutionFacts::new(),
        &[],
        0,
        &mut ExecutionBudget::new(),
    )
    .unwrap();
    assert_eq!(branches.len(), 2);
    for (branch, truth) in branches.iter().zip([true, false]) {
        assert!(matches!(branch.branch, ConditionBranch::Decided(value) if value == truth));
        let expected = Proposition::condition_is(comparison.clone(), !truth);
        assert!(
            branch
                .facts
                .iter()
                .any(|fact| fact.proposition() == &expected)
        );
        assert!(branch.obligations.is_empty());
    }
    let zero_known = unknown.assume_condition_field(comparison, true);
    assert_eq!(
        loop_condition_feasibility(&state, &condition, &zero_known).unwrap(),
        LoopConditionFeasibility::FalseOnly,
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(KernelMatch::scalar_output_count(), arms);
}
