use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/capturing-closures/closure.click");

fn capturing_closure_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/capturing-closures");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p
}

// A capturing closure passed as `&dyn Fn` carries its own contract, fixed to
// the values it captured, and a callee requiring a parameterized contract of
// it is answered by refinement from that contract.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.2s in the parallel gate"]
fn charon_capturing_closures_meet_parameterized_contracts() {
    let p = capturing_closure_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // The caller's facts about a captured value hold in the refinement: the
    // closure's bound on `k` is the caller's, not the contract's. `moved`
    // captures `k + 1`, whose bound the refinement's exact routes do not
    // derive from the caller's bound on `k`, so it is left unselected.
    let moved = "fn capturing_closures::moved(k: i32, x: i32) -> i32 {\n    requires 0 <= k and k <= 999;\n    requires 0 <= x and x <= 1000;\n    ensures result == x + k + 1;\n}\n";
    assert!(SIDECAR.contains(moved));
    let without_bound = SIDECAR
        .replacen("    requires 0 <= amount and amount <= 1000;\n", "", 1)
        .replacen(moved, "", 1);
    assert_ne!(without_bound, SIDECAR);
    ProgramVerificationSession::new_program_prepared(&without_bound, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // Keep the complete original-module checks above. Each mutation below
    // selects the full proof whose body or modular call must reject it.
    for (owner, before, after, expected) in [
        // A closure contract weaker than the one required.
        (
            "capturing_closures::caller",
            "    ensures result == y + k;\n",
            "    ensures result >= y;\n",
            "is missing prerequisite (precondition clause 1 of `__rust_q_I18_capturing_closures_I5_shift`)",
        ),
        // A closure that requires more than the contract provides.
        (
            "capturing_closures::caller",
            "    requires 0 <= y and y <= 1000;\n    requires 0 <= k",
            "    requires 0 <= y and y <= 10;\n    requires 0 <= k",
            "is missing prerequisite (precondition clause 1 of `__rust_q_I18_capturing_closures_I5_shift`)",
        ),
        // The callee fixes the contract's value to something else.
        (
            "capturing_closures::shift",
            "requires Adds(f, { amount: k });",
            "requires Adds(f, { amount: x });",
            "(in __rust_q_I18_capturing_closures_I5_shift)`",
        ),
        // A false closure contract.
        (
            "capturing_closures::moved.statement(1).call(0).argument(0)",
            "    ensures result == y + m;\n",
            "    ensures result == y + m + 1;\n",
            "moved.statement(1).call(0).argument(0))`",
        ),
        // A closure that captures nothing is its function.
        (
            "capturing_closures::plain",
            "    ensures result == y + 1;\n}\n\nfn capturing_closures::plain(",
            "    ensures result >= y;\n}\n\nfn capturing_closures::plain(",
            "does not satisfy named contract `Increments`",
        ),
    ] {
        let invalid = SIDECAR.replacen(before, after, 1);
        assert_ne!(invalid, SIDECAR, "{before}");
        let error = verify_rust_function(&invalid, &prepared, owner)
            .expect_err("a closure without the contract its use needs must fail");
        let rendered = format!("{error:?} {error}");
        assert!(rendered.contains(expected), "{rendered}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 7.4s in the parallel gate"]
fn charon_capturing_closure_tools_recheck_expanded_certificates() {
    let p = capturing_closure_project();
    for command in ["profile", "audit"] {
        assert_cli(&p, &[command]);
    }
    for claim in [
        "ensures result == y + k;",
        "fn capturing_closures::caller(k: i32, x: i32) -> i32 {\n    requires 0 <= k and k <= 1000;\n    requires 0 <= x and x <= 1000;\n    ‸ensures result == x + k;",
        "ensures result == x + k + 1;",
        "fn capturing_closures::plain(x: i32) -> i32 {\n    requires 0 <= x and x <= 1000;\n    ‸ensures result == x + 1;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: uses the pinned Charon executable for live capture"]
fn charon_capturing_closure_result_replays_at_the_written_argument() {
    let p = Project::new(
        "fn keep(_f: &dyn Fn(i32) -> i32, x: i32) -> i32 { x }\n\
         pub fn caller(k: i32, x: i32) -> i32 { keep(&|y| y + k, x) }\n",
    );
    fs::write(
        p.project_file(),
        r#"{"units":{"borrow":{"language":"rust","sources":{"borrow.rs":{}},"crate":{"name":"borrow","edition":"2021","features":[],"roots":["borrow::caller"],"files":["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let sidecar = r#"verifying "borrow.rs";

fn borrow::keep(_f: &dyn Fn(i32) -> i32, x: i32) -> i32 {
    ensures result == x;
}

fn borrow::caller.statement(0).call(0).argument(0)(y: i32) -> i32 {
    requires 0 <= k and k <= 1000;
    requires 0 <= y and y <= 1000;
    ensures result == y + k;
}

fn borrow::caller(k: i32, x: i32) -> i32 {
    requires 0 <= k and k <= 1000;
    ensures result == x;
} by {
    step_until(statement(0).call(0).entry);
    have statement(0).call(0).argument(0).result == statement(0).call(0).argument(0).result by close();
    step_until(function.exit);
}
"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == x;\n} ‸by {"),
            "--in-place",
        ],
    );
    let expanded = fs::read_to_string(p.root.join("borrow.click")).unwrap();
    assert!(!expanded.contains("_instance"), "{expanded}");
    assert!(!expanded.contains("{closure#"), "{expanded}");
    assert!(expanded.contains(".argument(0).result"), "{expanded}");
    assert_cli(&p, &["verify", "--locked"]);
}
