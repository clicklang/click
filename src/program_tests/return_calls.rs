use super::*;

use crate::languages::rust::test_support::return_call_fixture as fixture;
use crate::surface::expand_program_prepared_claim_source_by_label;
use serde_json::{Value, json};

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn returned_call_results_verify_expand_and_reject_false_claims() {
    let prepared = prepared_for_test(fixture("value")).unwrap();
    let source = r#"verifying "returns.rs";
fn identity(value: i32) -> i32 { ensures result == value; }
fn caller(value: i32) -> i32 { ensures result == value; } by {
    step_until(function.exit);
    have call(identity, 0).result == value by close();
}
"#;
    ProgramVerificationSession::new_program_prepared(source, &prepared).unwrap();
    let expanded = expand_program_prepared_claim_source_by_label(
        source,
        &prepared,
        // The caller's grouped proof, the source's only one.
        &crate::surface::claim_prepared(source, &prepared, "} ‸by {"),
    )
    .unwrap();
    assert!(expanded.contains("call(identity, 0).result"), "{expanded}");
    assert!(!expanded.contains("__rust_return_value"), "{expanded}");
    ProgramVerificationSession::new_program_prepared(&expanded, &prepared).unwrap();
    let invalid = source.replace(
        "fn caller(value: i32) -> i32 { ensures result == value; }",
        "fn caller(value: i32) -> i32 { ensures result != value; }",
    );
    assert_ne!(invalid, source);
    assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn short_circuit_arms_publish_one_result_and_replay() {
    use crate::surface::{
        ProgramVerificationSession, expand_program_prepared_claim_source_by_label,
        without_implicit_solve_for_claim,
    };

    for (operator, expected) in [("and", "false"), ("or", "true")] {
        let mut export = fixture("value");
        for function in &mut export.functions {
            function.parameters[0].value_type = Type::Bool;
            function.return_type = Type::Bool;
        }
        export.functions[1].mir.as_mut().unwrap().blocks[0].terminator =
            out::MirTerminator::ReturnValue {
                value: E::Binary {
                    operator: operator.into(),
                    left_type: Type::Bool,
                    right_type: Type::Bool,
                    left: Box::new(E::Local {
                        name: "value".into(),
                    }),
                    right: Box::new(E::Call {
                        function: "identity".into(),
                        arguments: vec![E::Not {
                            value: Box::new(E::Local {
                                name: "value".into(),
                            }),
                        }],
                    }),
                },
            };
        let (functions, _) = lower(&export).unwrap();
        let caller = functions.iter().find(|f| f.name() == "caller").unwrap();
        let body = format!("{:?}", caller.prelowered_kernel_function().unwrap().body());
        assert!(!body.contains("__rust_checked_"), "{body}");
        let prepared = prepared_for_test(export).unwrap();
        let source = format!(
            r#"verifying "returns.rs";
fn identity(value: bool) -> bool {{ ensures result == value; }}
fn caller(value: bool) -> bool {{ ensures result == {expected}; }}
"#
        );
        let claim = "fn caller(value: bool) -> bool { ‸ensures";
        let expanded = expand_program_prepared_claim_source_by_label(
            &source,
            &prepared,
            &crate::surface::claim_prepared(&source, &prepared, claim),
        )
        .unwrap_or_else(|error| panic!("{}", error.report()));
        assert!(!expanded.contains("__rust_checked_"), "{expanded}");
        without_implicit_solve_for_claim(
            &crate::surface::claim_prepared(&expanded, &prepared, claim),
            || {
                ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
                    .map(|_| ())
                    .map_err(|error| error.report())
            },
        )
        .unwrap();
    }
}

/// A claim selected by its Rust path is the one the checker enters under
/// its importer name, so checking it with the implicit closer off visits it.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn a_claim_selected_by_its_rust_path_is_checked_without_the_closer() {
    use crate::languages::rust::names::path_name;
    use crate::surface::without_implicit_solve_for_claim;

    let mut export = fixture("value");
    let identity = path_name(&["quad", "identity"]);
    export.functions[0].name = identity.clone();
    export.functions[1].name = path_name(&["quad", "caller"]);
    export.functions[1].mir.as_mut().unwrap().blocks[0].terminator =
        out::MirTerminator::ReturnValue {
            value: E::Call {
                function: identity,
                arguments: vec![E::Local {
                    name: "value".into(),
                }],
            },
        };
    let prepared = prepared_for_test(export).unwrap();
    let source = r#"verifying "returns.rs";
fn quad::identity(value: i32) -> i32 { ensures result == value; }
fn quad::caller(value: i32) -> i32 { ensures result == value; } by {
    step_until(function.exit);
}
"#;
    let claim = "} ‸by {";
    let expanded = expand_program_prepared_claim_source_by_label(
        source,
        &prepared,
        &crate::surface::claim_prepared(source, &prepared, claim),
    )
    .unwrap_or_else(|error| panic!("{}", error.report()));
    without_implicit_solve_for_claim(
        &crate::surface::claim_prepared(&expanded, &prepared, claim),
        || {
            ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
                .map(|_| ())
                .map_err(|error| error.report())
        },
    )
    .unwrap();
}

fn local(name: &str) -> Value {
    json!({"kind":"local", "name":name})
}

fn integer(value: i32) -> Value {
    json!({"kind":"integer", "value":value})
}

fn binary(operator: &str, ty: &str, left: Value, right: Value) -> Value {
    json!({"kind":"binary", "operator":operator, "left_type":{"kind":ty}, "right_type":{"kind":ty}, "left":left, "right":right})
}

fn verify_operand_expansion(export: RustExport, source: &str) {
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared).unwrap();
    let expanded = expand_program_prepared_claim_source_by_label(
        source,
        &prepared,
        // The caller's grouped proof, the source's only one.
        &crate::surface::claim_prepared(source, &prepared, "} ‸by {"),
    )
    .unwrap();
    assert!(!expanded.contains("__rust_checked_"), "{expanded}");
    ProgramVerificationSession::new_program_prepared(&expanded, &prepared).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn operand_capture_keeps_the_read_before_a_mutating_call() {
    let mut export = fixture("unused");
    let span = json!({"line":1,"column":1});
    export.functions[0] = serde_json::from_value(json!({
        "name":"bump", "return_type":{"kind":"i32"},
        "parameters":[{"name":"target", "value_type":{"kind":"reference", "mutable":true, "pointee":{"kind":"i32"}}, "span":span}],
        "body":[], "mir":{"locals":[], "blocks":[{"statements":[{"kind":"assign", "target":{"kind":"deref", "reference":local("target"), "value_type":{"kind":"i32"}}, "value":integer(9)}], "terminator":{"kind":"return_value", "value":integer(2)}}]}, "span":span
    })).unwrap();
    export.functions[1].parameters = export.functions[0].parameters.clone();
    export.functions[1].mir.as_mut().unwrap().blocks[0].terminator =
        out::MirTerminator::ReturnValue {
            value: serde_json::from_value(binary(
                "add",
                "i32",
                json!({"kind":"deref", "reference":local("target"), "value_type":{"kind":"i32"}}),
                json!({"kind":"call", "function":"bump", "arguments":[local("target")]}),
            ))
            .unwrap(),
        };
    verify_operand_expansion(
        export,
        r#"verifying "returns.rs";
fn bump(target: &mut i32) -> i32 { owns *target; ensures *target == 9; ensures result == 2; }
fn caller(target: &mut i32) -> i32 { owns *target; requires *target == 1; ensures *target == 9; ensures result == 3; } by { step_until(function.exit); close(); }
"#,
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust array-repeat expansion"]
fn array_repeat_evaluates_its_operand_once_including_zero_elements() {
    for length in [0, 3] {
        let mut export = fixture("unused");
        let span = json!({"line":1,"column":1});
        let deref =
            json!({"kind":"deref", "reference":local("target"), "value_type":{"kind":"i32"}});
        export.functions[0] = serde_json::from_value(json!({
            "name":"tick", "return_type":{"kind":"i32"},
            "parameters":[{"name":"target", "value_type":{"kind":"reference", "mutable":true, "pointee":{"kind":"i32"}}, "span":span}],
            "body":[], "mir":{"locals":[], "blocks":[{"statements":[{"kind":"assign", "target":deref, "value":binary("add", "i32", deref.clone(), integer(1))}], "terminator":{"kind":"return_value", "value":integer(2)}}]}, "span":span
        })).unwrap();
        export.functions[1].parameters = export.functions[0].parameters.clone();
        let mir = export.functions[1].mir.as_mut().unwrap();
        mir.locals.push(serde_json::from_value(json!({"name":"items", "value_type":{"kind":"array", "element":{"kind":"i32"}, "length":length}, "span":span})).unwrap());
        mir.blocks[0].statements.push(serde_json::from_value(json!({
            "kind":"assign", "target":local("items"),
            "value":{"kind":"repeat", "length":length, "value":{"kind":"call", "function":"tick", "arguments":[local("target")]}}
        })).unwrap());
        mir.blocks[0].terminator = out::MirTerminator::ReturnValue {
            value: serde_json::from_value(deref).unwrap(),
        };
        verify_operand_expansion(
            export,
            r#"verifying "returns.rs";
fn tick(target: &mut i32) -> i32 { owns *target; requires *target >= 0; requires *target < 10; ensures *target == old(*target) + 1; ensures result == 2; }
fn caller(target: &mut i32) -> i32 { owns *target; requires *target == 1; ensures *target == 2; ensures result == 2; } by { step_until(function.exit); close(); }
"#,
        );
    }
}
