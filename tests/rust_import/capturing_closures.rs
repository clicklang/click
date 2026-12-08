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
    let moved = "fn capturing_closures::moved(k: i32, x: i32) -> i32 {\n    requires 0 <= k and k <= 999;\n    requires 0 <= x and x <= 1000;\n    ensures result == x + k + 1;\n} by {\n    step_until(function.exit);\n    // `m = k + 1` does not overflow, so its Integer value is `k`'s plus one.\n    have to_integer(k + 1) == to_integer(k) + 1 by close();\n    close();\n}\n";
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
            "unproved obligation: `Adds(statement(0).call(0).argument(0).result, { amount: k })`",
        ),
        // A closure that requires more than the contract provides.
        (
            "capturing_closures::caller",
            "    requires 0 <= y and y <= 1000;\n    requires 0 <= k",
            "    requires 0 <= y and y <= 10;\n    requires 0 <= k",
            "unproved obligation: `Adds(statement(0).call(0).argument(0).result, { amount: k })`",
        ),
        // The callee fixes the contract's value to something else.
        (
            "capturing_closures::shift",
            "requires Adds(f, { amount: k });",
            "requires Adds(f, { amount: x });",
            "(in capturing_closures::shift)`",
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
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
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

const CLOSURE_CALL_SOURCE: &str = "fn shift(f: impl Fn(i32) -> i32, x: i32, k: i32) -> i32 {\n    if k == 0 { x } else { f(x) }\n}\n\npub fn caller(k: i32, x: i32) -> i32 {\n    shift(|y| y + k, x, k)\n}\n";

fn closure_call_sidecar(closure_ensures: &str, proof: &str) -> String {
    format!(
        "verifying \"borrow.rs\";
contract fn Adds(x: i32) -> i32 {{
    let amount: i32;
    requires 0 <= x and x <= 1000;
    requires 0 <= amount and amount <= 1000;
    ensures 0 <= result and result <= 2000;
    ensures result == x + amount;
}}
fn borrow::shift(f: impl Fn(i32) -> i32, x: i32, k: i32) -> i32 {{
    requires Adds(f, {{ amount: k }});
    requires 0 <= x and x <= 1000;
    requires 0 <= k and k <= 1000;
    ensures result == x + k;
}}
fn borrow::caller.statement(0).call(0).argument(0)(y: i32) -> i32 {{
    requires 0 <= y and y <= 1000;
    requires 0 <= k and k <= 1000;
    ensures 0 <= result and result <= 2000;
    ensures {closure_ensures};
}}
fn borrow::caller(k: i32, x: i32) -> i32 {{
    requires 0 <= k and k <= 1000;
    requires 0 <= x and x <= 1000;
    ensures result == x + k;
}}{proof}
"
    )
}

// A plain proof passes a capturing closure to a callee requiring a
// parameterized contract of it: the call check reads the contract fact the
// closure value carries, by its address, and records it as a consulted
// premise. A closure contract too weak for the required one is refused, the
// requirement spelled as written; `argument(j)` past the call's last
// argument is refused with the call's argument count.
#[test]
fn a_capturing_closure_meets_a_required_contract_in_a_plain_proof() {
    let p = gate_fixtures::project("capturing-closure-call", CLOSURE_CALL_SOURCE);
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(
        &closure_call_sidecar("result == y + k", ""),
        &prepared,
    )
    .unwrap_or_else(|error| panic!("{error:?}"));
    let error = ProgramVerificationSession::new_program_prepared(
        &closure_call_sidecar("result >= y", ""),
        &prepared,
    )
    .err()
    .expect("`result >= y` does not refine `Adds` with amount `k`");
    let rendered = format!("{error:?} {error}");
    assert!(
        rendered.contains("unproved obligation")
            && rendered.contains("Adds(statement(0).call(0).argument(0).result, { amount: k })"),
        "{rendered}"
    );
    let error = ProgramVerificationSession::new_program_prepared(
        &closure_call_sidecar(
            "result == y + k",
            " by {\n    step_until(statement(0).call(0).entry);\n    have Adds(statement(0).call(0).argument(3).result, { amount: k }) by close();\n    step_until(function.exit);\n}",
        ),
        &prepared,
    )
    .err()
    .expect("the call passes three arguments");
    let rendered = format!("{error:?} {error}");
    assert!(
        rendered.contains("`statement(0).call(0)` passes 3 arguments, so `argument(3)` names none"),
        "{rendered}"
    );
}
