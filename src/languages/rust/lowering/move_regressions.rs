/// Both edges of `discard(pass(d))` move a record. Only the first edge
/// reads a named local. Neither may be relabeled as a copy.
#[test]
fn a_retained_record_result_and_its_input_are_each_moved_once() {
    use crate::languages::rust::{names::qualified_name, schema::MirTerminator, test_support};

    let fixture = test_support::owned_drop_fixture();
    let finish = qualified_name(["owned_drop", "finish"]);
    for (local, expected) in [
        (true, "record copies require"),
        (false, "owned call metadata disagrees with operand"),
    ] {
        let mut export = fixture.clone();
        let mir = export
            .functions
            .iter_mut()
            .find(|f| f.name == finish)
            .unwrap()
            .mir
            .as_mut()
            .unwrap();
        let argument = mir
            .blocks
            .iter_mut()
            .find_map(|block| {
                let MirTerminator::Call {
                    owned_arguments, ..
                } = &mut block.terminator
                else {
                    return None;
                };
                owned_arguments
                    .iter_mut()
                    .find(|a| a.local.is_some() == local)
            })
            .expect("the local and the retained result each feed an owned parameter");
        assert!(argument.moved);
        argument.moved = false;
        let Err(error) = super::lower(&export) else {
            panic!("an owning record was copied")
        };
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn generated_call_results_do_not_reuse_later_mir_call_identities() {
    use crate::kernel::ProgramStatement;
    use crate::languages::rust::schema::RustExport;
    use serde_json::json;
    let span = json!({"line": 1, "column": 1});
    let export: RustExport = serde_json::from_value(json!({
        "schema": super::super::schema::SCHEMA,
        "compiler_commit": "test", "target": super::super::schema::TARGET,
        "edition": "2021", "overflow_checks": true, "panic": "abort",
        "mir_opt_level": 0, "logical_source": "calls.rs", "records": [],
        "functions": [
            {"name": "read", "return_type": {"kind": "u32"},
             "parameters": [], "body": [], "mir": null, "external": true,
             "span": span},
            {"name": "caller", "return_type": {"kind": "u32"},
             "parameters": [], "body": [], "span": span,
             "mir": {"locals": [
                 {"name": "first", "value_type": {"kind": "u32"}, "span": span},
                 {"name": 0, "value_type": {"kind": "u32"}, "span": span}
             ], "blocks": [
                 {"statements": [], "terminator": {"kind": "call",
                  "function": "read", "arguments": [], "destination": "first",
                  "target": 1}},
                 {"statements": [], "terminator": {"kind": "call",
                  "function": "read", "arguments": [], "destination": "unused",
                  "target": 2, "result": 0}},
                 {"statements": [{"kind": "assign",
                  "target": {"kind": "local", "name": 0},
                  "value": {"kind": "call_result", "call": 0, "function": "read"}}],
                  "terminator": {"kind": "return"}}
             ]}}
        ]
    }))
    .unwrap();
    let (functions, _) = super::lower(&export).unwrap();
    let caller = functions.iter().find(|f| f.name() == "caller").unwrap();
    fn collect(statement: &ProgramStatement, calls: &mut Vec<u32>) {
        match statement {
            ProgramStatement::Seq(statements) => {
                for statement in statements.iter() {
                    collect(statement, calls);
                }
            }
            ProgramStatement::CallResult { call, .. } => calls.push(*call),
            _ => {}
        }
    }
    let mut calls = Vec::new();
    collect(
        caller.prelowered_kernel_function().unwrap().body(),
        &mut calls,
    );
    assert_eq!(
        calls,
        [1, 0],
        "the generated call precedes the supplied MIR call"
    );
}

/// An operand that is a local, a literal or a borrow of a local is read
/// where its operator or call reads it: `y = x + 1` and `f(x, &mut y)`
/// declare no capture local.
#[test]
fn direct_operands_are_read_without_capture_locals() {
    use crate::languages::rust::schema::RustExport;
    use serde_json::json;
    let span = json!({"line": 1, "column": 1});
    let u32_type = json!({"kind": "u32"});
    let local = |name: &str| json!({"kind": "local", "name": name});
    let export: RustExport = serde_json::from_value(json!({
        "schema": super::super::schema::SCHEMA,
        "compiler_commit": "test", "target": super::super::schema::TARGET,
        "edition": "2021", "overflow_checks": true, "panic": "abort",
        "mir_opt_level": 0, "logical_source": "operands.rs", "records": [],
        "functions": [
            {"name": "f", "return_type": {"kind": "unit"},
             "parameters": [
                 {"name": "a", "value_type": u32_type, "span": span},
                 {"name": "b", "value_type": {"kind": "reference", "mutable": true,
                  "pointee": u32_type}, "span": span}
             ], "body": [], "mir": null, "external": true, "span": span},
            {"name": "caller", "return_type": {"kind": "unit"},
             "parameters": [{"name": "x", "value_type": u32_type, "span": span}],
             "body": [], "span": span,
             "mir": {"locals": [
                 {"name": "y", "value_type": u32_type, "span": span},
                 {"name": "unit", "value_type": {"kind": "unit"}, "span": span}
             ], "blocks": [
                 {"statements": [{"kind": "assign", "target": local("y"),
                   "value": {"kind": "binary", "operator": "add",
                    "left_type": u32_type, "right_type": u32_type,
                    "left": local("x"),
                    "right": {"kind": "unsigned_integer", "value": 1,
                              "value_type": u32_type}}}],
                  "terminator": {"kind": "call", "function": "f",
                   "arguments": [local("x"), {"kind": "borrow", "place": local("y"),
                    "value_type": {"kind": "reference", "mutable": true,
                                   "pointee": u32_type}}],
                   "destination": "unit", "target": 1}},
                 {"statements": [], "terminator": {"kind": "return"}}
             ]}}
        ]
    }))
    .unwrap();
    let (functions, _) = super::lower(&export).unwrap();
    let caller = functions.iter().find(|f| f.name() == "caller").unwrap();
    let body = format!("{:?}", caller.prelowered_kernel_function().unwrap().body());
    assert!(!body.contains("__rust_checked"), "{body}");
}

/// A method has a receiver before its value argument. Both a sequence
/// and a ring buffer take the same moved record through that argument.
#[test]
fn inline_record_calls_keep_their_layout_and_transfer_kind() {
    use crate::languages::rust::{
        names::{display_rust_names, qualified_name},
        schema::MirTerminator,
        test_support,
    };

    let mut export = test_support::locked_crate(
        "inline_records",
        include_bytes!("../../../../design/charon-trial/inline-records/click.project.json"),
        "borrow.rs",
        include_bytes!("../../../../design/charon-trial/inline-records/borrow.rs"),
        include_bytes!(
            "../../../../design/charon-trial/inline-records/.click/captures/inline_records/borrow.rs.ullbc"
        ),
    );
    let (functions, layouts) = super::lower(&export).unwrap();
    let (_, row) = layouts
        .iter()
        .find(|(name, _)| display_rust_names(name) == "inline_records::Row<u32>")
        .unwrap();
    let product = row.product().unwrap();
    assert_eq!(&*product.fields, &["tag", "value"]);
    assert_eq!(row.field("tag").unwrap().offset().bytes(), Some(4));
    assert_eq!(row.field("value").unwrap().offset().bytes(), Some(0));
    let mut bad = row.clone();
    for fields in [
        vec!["tag".into(), "tag".into()],
        vec!["value".into()],
        vec!["tag".into(), "other".into()],
    ] {
        assert!(bad.bind_product(product.value_type, fields).is_err());
    }

    // The address of the parameter d is private to its callee. Having
    // that parameter must not change the status of a different local d.
    let addresses = crate::languages::c::address_taken::summarize_address_taken(&functions);
    assert!(
        addresses
            .never_taken()
            .iter()
            .any(|name| name.source_name() == "d" && name.local_id().is_some())
    );

    for name in ["append", "enqueue"] {
        let function = qualified_name(["inline_records", name]);
        let body = export
            .functions
            .iter_mut()
            .find(|f| f.name == function)
            .unwrap()
            .mir
            .as_mut()
            .unwrap();
        let transfer = body
            .blocks
            .iter_mut()
            .find_map(|block| {
                let MirTerminator::Call {
                    owned_arguments, ..
                } = &mut block.terminator
                else {
                    return None;
                };
                owned_arguments.first_mut()
            })
            .expect("record argument");
        assert_eq!(transfer.index, 1);
        assert_eq!(transfer.local.as_ref().unwrap().source_name(), Some("d"));
        assert!(transfer.moved);
        if name == "enqueue" {
            transfer.moved = false;
        }
    }
    let Err(error) = super::lower(&export) else {
        panic!("a copy would duplicate the payload owner");
    };
    assert!(error.contains("record copies require"), "{error}");
}
