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
            ProgramValue::Int8(OldMachineTerm::narrow_constant(T::Int8, 0xff)),
            u32::MAX,
        ),
        (
            ProgramValue::UInt8(OldMachineTerm::narrow_constant(T::UInt8, 0xff)),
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

mod scaling_tests {
    use super::*;
    include!("../../../scaling_tests/kernel/eval/statements/unsigned_switch_tests.rs");
}
