use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/loop-control/control.click");

/// `break` from a `while` or `loop` body, `continue`, and a guard over a
/// narrow counter import as C loops; each exit runs its own path to the code
/// after the loop.
#[test]
fn charon_loop_control_verifies_break_and_continue() {
    let p = Project::from_fixture("design/charon-trial/loop-control");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    let witness = r#"fn count_evens(n: i32) -> i32 {
    requires n == 4i32;
    ensures result == 2i32;
} by {
    step_until(function.exit);
}"#;
    let gate = with_rust_fixture_contract(SIDECAR, "count_evens", witness);
    ProgramVerificationSession::new_program_prepared(&gate, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // `scan` can leave through its break at 3.
    let before = "fn scan(n: i32) -> i32 {\n    requires n >= 0;\n    ensures 0i32 <= result and result <= n;";
    let after = "fn scan(n: i32) -> i32 {\n    requires n >= 0;\n    ensures result == 0i32;";
    assert!(SIDECAR.contains(before), "{before}");
    assert_proof_failure(&SIDECAR.replacen(before, after, 1), &prepared, "scan");

    // `break i` can return before `i` reaches `limit`. A concrete witness
    // exercises that exit without rechecking the general loop invariant and
    // searching for an impossible symbolic postcondition. Check its true
    // result first so an execution failure cannot pass the negative test.
    let witness = r#"verifying "control.rs";
fn first_stop(n: i32, limit: i32) -> i32 {
    requires n == 0i32 and limit == 1i32;
    ensures result == 0i32;
} by {
    step_until(function.exit);
}"#;
    ProgramVerificationSession::new_program_prepared(witness, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let invalid = witness.replace("ensures result == 0i32;", "ensures result == limit;");
    assert_ne!(witness, invalid);
    assert_proof_failure(&invalid, &prepared, "first_stop");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: symbolic continue proof took 4.8s in the focused gate profile"]
fn charon_continue_loop_verifies_symbolically() {
    let p = Project::from_fixture("design/charon-trial/loop-control");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    verify_rust_function(SIDECAR, &prepared, "count_evens")
        .unwrap_or_else(|error| panic!("{error:?}"));

    // The `continue` path needs the invariant to keep `evens` below `i`.
    let before = "        invariant 0i32 <= i and i <= n and 0i32 <= evens and evens <= i;\n";
    let after = "        invariant 0i32 <= i and i <= n and 0i32 <= evens;\n";
    assert!(SIDECAR.contains(before), "{before}");
    assert_proof_failure(
        &SIDECAR.replacen(before, after, 1),
        &prepared,
        "count_evens",
    );
}

/// `span(h, b)` keeps its name and arguments across a pass, and covers `*b` only
/// after the pass has raised `*h`. It does not answer for the `*b` of the loop
/// head as well as for itself.
#[test]
fn charon_loop_pass_cannot_move_a_cell_into_a_span_it_keeps() {
    let p = Project::new(
        "pub fn grow(h: &mut i32, b: &mut i32) { *h = 1; *b = 7; }
pub fn shrink(h: &mut i32, b: &mut i32) { *h = 0; *b = 5; }
pub fn keeps(h: &mut i32, b: &mut i32) -> i32 {
    let mut i: i32 = 0;
    while i < 3 { i = i + 1; grow(h, b); }
    0
}
pub fn returns(h: &mut i32, b: &mut i32) -> i32 {
    let mut i: i32 = 0;
    while i < 3 { i = i + 1; grow(h, b); shrink(h, b); }
    0
}",
    );
    let sidecar = |function: &str| {
        format!(
            "verifying \"borrow.rs\";
resource span(h: *mut i32, b: *mut i32) {{ owns *h; owns b[0..*h]; }}
extern fn grow(h: &mut i32, b: &mut i32) {{
    consumes *b;
    owns span(h, b);
    ensures *h == 1;
}}
extern fn shrink(h: &mut i32, b: &mut i32) {{
    requires *h == 1;
    owns span(h, b);
    produces *b;
    ensures *h == 0;
}}
fn {function}(h: &mut i32, b: &mut i32) -> i32 {{
    owns span(h, b);
    owns *b;
    ensures result == 0;
}} by {{
    step_until(loop(0).entry);
    loop {{ decreases 3 - i; invariant 0 <= i and i <= 3; }}
    step_until(function.exit);
    close();
}}"
        )
    };
    let returns = sidecar("returns");
    fs::write(p.root.join("borrow.click"), &returns).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&returns, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let error = ProgramVerificationSession::new_program_prepared(&sidecar("keeps"), &prepared)
        .err()
        .expect("the pass does not return `*b`");
    let rendered = format!("{error:?}");
    assert!(
        rendered.contains("loop state join changes resource ownership"),
        "{rendered}"
    );
}

fn assert_proof_failure(
    source: &str,
    prepared: &click::languages::rust::PreparedRustImport,
    function: &str,
) {
    let error =
        verify_rust_function(source, prepared, function).expect_err("false claim must fail");
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{function}: {error}"
    );
    let rendered = format!("{error:?} {error}");
    assert!(rendered.contains(function), "{function}: {rendered}");
}

/// Every exit of an imported `while` with a `break` is a `break`, and these two
/// disagree on `x`. Both leave the view the body opened in the loop, so they
/// hold the same resources. Once `take` has `cell(p)`, neither gives `*p`.
#[test]
fn a_while_with_a_break_opens_a_view_between_its_exits() {
    let p = Project::new(
        "pub fn take(p: &mut i32) { *p = 7; }
pub fn scan(p: &mut i32, n: i32) -> i32 {
    let mut k = 0;
    let mut x = 0;
    while k < n {
        x = *p;
        if x > 3 {
            break;
        }
        k += 1;
    }
    0
}
pub fn stale(p: &mut i32, n: i32) -> i32 {
    let mut k = 0;
    let mut x = 0;
    while k < n {
        x = *p;
        if x > 3 {
            break;
        }
        k += 1;
    }
    take(p);
    *p
}",
    );
    p.refresh().unwrap();
    let verify = |function: &str, clauses: &str| {
        let sidecar = format!(
            "verifying \"borrow.rs\";
resource cell(p: *mut i32) {{ owns *p; }}
fn take(p: &mut i32) {{ consumes cell(p); }} by {{
    unfold(cell(p)); step_until(function.exit); close();
}}
fn {function}(p: &mut i32, n: i32) -> i32 {{ {clauses} requires 0 <= n; }} by {{
    step_until(loop(0).entry);
    loop {{
        decreases n - k;
        invariant 0 <= k and k <= n;
        views cell(p);
        maintain by {{ unfold(cell(p)); close(); }}
    }}
    step_until(function.exit); close();
}}
"
        );
        fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
        ProgramVerificationSession::new_program_prepared(&sidecar, p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    verify("scan", "owns cell(p); ensures result == 0;").unwrap();
    let error = verify("stale", "consumes cell(p);").unwrap_err();
    assert!(
        error.contains("missing resource fact `views p[0]`"),
        "{error}"
    );
}
