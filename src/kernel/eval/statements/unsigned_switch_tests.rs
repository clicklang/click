use super::*;

fn dispatch(
    selector: ProgramValue,
    cases: Vec<SwitchCase>,
    facts: &PureFactContext,
) -> StatementOutcome {
    execute_execution_statement(
        &ExecutionState::new(),
        &crate::kernel::program_switch(ProgramExpression::value(selector), cases),
        facts,
    )
    .expect("established selector must choose one switch path")
}

fn returning_case(value: Option<u32>, result: u32) -> SwitchCase {
    SwitchCase {
        value,
        body: Box::new(ProgramStatement::Return(ProgramExpression::value(int32(
            result,
        )))),
    }
}

#[test]
fn switch_cases_use_the_promoted_value_of_signed_unsigned_and_boolean_selectors() {
    use MachineIntegerType as T;
    for (value, label) in [
        (
            ProgramValue::Int8(crate::kernel::RetainedInt8::from_written_word(
                OldMachineTerm::narrow_constant(T::Int8, 0xff),
            )),
            u32::MAX,
        ),
        (
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                OldMachineTerm::narrow_constant(T::UInt8, 0xff),
            )),
            255,
        ),
        (ProgramValue::bool_constant(true), 1),
        (ProgramValue::bool_constant(false), 0),
    ] {
        let outcome = dispatch(
            value,
            vec![returning_case(Some(label), 1), returning_case(None, 0)],
            &PureFactContext::new(),
        );
        assert!(
            matches!(outcome, StatementOutcome::Return { value, .. } if value.matches_native(&int32(1)))
        );
    }
}

#[test]
fn boolean_match_local_reaches_promoted_switch_guard_without_arm_output() {
    use crate::kernel::{
        AlgebraicBitvectorMatchArm, KernelMatch, KernelTermExport, KernelTermImport,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let written = OldMachineTerm::AlgebraicMatch {
        scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
        arms: vec![AlgebraicBitvectorMatchArm {
            variant: "Arm".into(),
            bindings: vec![],
            binding_names: Default::default(),
            body: OldMachineTerm::literal_word(MachineIntegerType::UInt8, 2),
        }],
    };
    let root = KernelTermImport::default().boolean_word_match(&written);
    let name = "boolean_match_selector";
    let state = ExecutionState::new().with_retained_local(name, root.clone().into());
    let expression = ProgramExpression::Variable(name.into());
    let assumptions = PureFactContext::new();
    let expected = root.boolean_match_truth().expect("Boolean match truth");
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
    .expect("one selector path");
    let ExpressionOutcome::Value(Some(selector)) = selected.outcome else {
        panic!("expected a promoted Boolean selector");
    };
    let guard = selector.case_condition(1);
    let (format, CompareRelation::Equal, [selected, label]) =
        guard.producer_view().comparison().expect("switch equality")
    else {
        panic!("expected equality with the case label");
    };
    assert_eq!(format, MachineIntegerType::Int32);
    assert!(matches!(selected, MachineOperandView::Shared(root)
        if matches!(root.node(), KernelTermNode::BoolCast { operand, .. } if operand == &expected)));
    assert_eq!(label.written_word32(), Some(1));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    assert!(!root.has_cached_native_argument());
}

mod scaling_tests {
    use super::*;
    include!("../../../scaling_tests/kernel/eval/statements/unsigned_switch_tests.rs");
}
