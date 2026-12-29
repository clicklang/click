use super::*;

/// Whether a loop can lose a struct's padding is asked of its body alone, one
/// keyed lookup for each call in it, however many functions the program has.
#[test]
fn asking_whether_a_loop_loses_padding_is_linear_in_its_body() {
    let work = |calls: usize, functions: usize| {
        let mut environment = ExecutionEnvironment::new();
        for index in 0..functions {
            let function = ProgramFunction::new(
                ProgramType::Void,
                format!("f{index}"),
                vec![],
                ProgramStatement::Skip,
            )
            .with_contract(
                vec![],
                vec![],
                vec![],
                vec![crate::kernel::FunctionContractClaim::body_safety()],
                true,
            );
            environment = environment.with_external_function_rule(
                crate::kernel::program_external_function_rule(function).unwrap(),
            );
        }
        let call = |index: usize, name: String| {
            crate::kernel::program_call_value(index as u32, name, vec![]).0
        };
        let body = |last: ProgramStatement| {
            (0..calls).fold(last, |rest, index| {
                let branch = ProgramStatement::If {
                    condition: crate::kernel::program_expression::variable("c"),
                    then_branch: Box::new(call(index, format!("f{}", index % functions))),
                    else_branch: Box::new(ProgramStatement::Skip),
                };
                ProgramStatement::seq(std::sync::Arc::new(branch), std::sync::Arc::new(rest))
            })
        };
        let ask = |body: &ProgramStatement| {
            crate::instrumentation::measure_deterministic_work(|| {
                statement_may_leave_padding(body, Some(&environment))
            })
        };
        let (known, work) = ask(&body(ProgramStatement::Skip));
        assert!(!known, "no function takes a struct");
        let (unknown, _) = ask(&body(call(calls, "undeclared".into())));
        assert!(unknown, "a function that is not known may take one");
        work
    };
    let by_body = [16, 64, 256].map(|calls| work(calls, 8));
    assert!(
        by_body.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{by_body:?}"
    );
    let by_program = [8, 64, 512].map(|functions| work(16, functions));
    assert!(
        by_program.iter().all(|work| *work <= by_program[0] + 16),
        "{by_program:?}"
    );
}
