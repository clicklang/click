use super::super::test_support::return_call_fixture as fixture;
use super::*;

fn operations<'a>(statement: &'a ProgramStatement, result: &mut Vec<&'a ProgramStatement>) {
    match statement {
        ProgramStatement::Seq(statements) => {
            for statement in statements.iter() {
                operations(statement, result);
            }
        }
        ProgramStatement::Skip => (),
        statement => result.push(statement),
    }
}

#[test]
fn returned_calls_use_step_results_without_declaring_a_return_local() {
    for parameter in ["value", "__rust_return_value", "__rust_return_value_"] {
        let export = fixture(parameter);
        let (functions, _) = super::lower(&export).unwrap();
        let caller = functions.iter().find(|f| f.name() == "caller").unwrap();
        assert_eq!(caller.parameters()[0].name(), parameter);
        let mut body = Vec::new();
        operations(
            caller.prelowered_kernel_function().unwrap().body(),
            &mut body,
        );
        assert_eq!(
            body.len(),
            2,
            "no declaration or assignment should be inserted"
        );
        assert!(
            matches!(body[0], ProgramStatement::CallResult { call: 0, function_name, .. } if function_name == "identity")
        );
        assert!(
            matches!(body[1], ProgramStatement::Return(ProgramExpression::Cast { expression, .. }) if matches!(expression.as_ref(), ProgramExpression::StepResult {
            step: 0, origin: StepOrigin::Call(function), ends: true,
        } if function == "identity"))
        );
    }
}

#[test]
fn returned_calls_preserve_nested_argument_order_and_distinct_results() {
    let mut export = fixture("value");
    let mut second = export.functions[0].clone();
    second.name = "second".into();
    let mut choose = export.functions[0].clone();
    choose.name = "choose".into();
    let mut extra = choose.parameters[0].clone();
    extra.name = "ignored".into();
    choose.parameters.insert(0, extra);
    export.functions.extend([second, choose]);
    export.functions[1].mir.as_mut().unwrap().blocks[0].terminator =
        crate::languages::rust::schema::MirTerminator::ReturnValue {
            value: E::Call {
                function: "choose".into(),
                arguments: ["identity", "second"]
                    .map(|function| E::Call {
                        function: function.into(),
                        arguments: vec![E::Local {
                            name: "value".into(),
                        }],
                    })
                    .into(),
            },
        };
    let (functions, _) = super::lower(&export).unwrap();
    let caller = functions.iter().find(|f| f.name() == "caller").unwrap();
    let mut body = Vec::new();
    operations(
        caller.prelowered_kernel_function().unwrap().body(),
        &mut body,
    );
    let calls = body
        .iter()
        .filter_map(|statement| match statement {
            ProgramStatement::CallResult {
                call,
                function_name,
                ..
            } => Some((*call, function_name.as_str())),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls, [(0, "identity"), (1, "second"), (2, "choose")]);
    assert!(
        matches!(body.last().unwrap(), ProgramStatement::Return(ProgramExpression::Cast { expression, .. }) if matches!(expression.as_ref(), ProgramExpression::StepResult {
        step: 2, origin: StepOrigin::Call(function), ends: true,
    } if function == "choose"))
    );
}
