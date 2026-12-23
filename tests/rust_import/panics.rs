use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/panics/panics.click");

/// A Rust panic, `assert!`, `assert_eq!`, `assert_ne!`, `panic!`,
/// `unreachable!`, `unwrap` or `expect`, is an obligation that the call never reaches it: each verifies
/// under the precondition that rules it out, and without it the refusal
/// names the panic by its message.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn charon_panics_are_obligations() {
    let p = Project::from_fixture("design/charon-trial/panics");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, expected) in [
        (
            "fn above_three(x: u32) -> u32 {\n    requires x > 3;\n",
            "Rust panic `assertion failed: x > 3`",
        ),
        (
            "fn with_message(x: u32) -> u32 {\n    requires x > 3;\n",
            "Rust panic `too small`",
        ),
        (
            "fn formatted(x: u32) -> u32 {\n    requires x > 3;\n",
            "Rust panic `formatted message`",
        ),
        (
            "fn nonzero(x: u32) -> u32 {\n    requires x != 0;\n",
            "Rust panic `zero`",
        ),
        (
            "fn classify(x: u8) -> u8 {\n    requires x <= 1u8;\n",
            "Rust panic `internal error: entered unreachable code`",
        ),
        (
            "fn unwrapped(o: Option<u32>) -> u32 {\n    requires o != Option<u32>::None;\n",
            "precondition clause 1",
        ),
        (
            "fn same(x: u32, y: u32) -> u32 {\n    requires x == y;\n",
            "Rust panic `assertion left == right failed`",
        ),
        (
            "fn distinct(x: i64, y: i64) -> i64 {\n    requires x > y;\n",
            "Rust panic `assertion left != right failed`",
        ),
    ] {
        let function = SIDECAR
            .split("\nfn ")
            .skip(1)
            .map(|function| format!("fn {function}"))
            .find(|function| function.starts_with(before))
            .unwrap_or_else(|| panic!("{before}"));
        let (header, _) = before.split_once('\n').unwrap();
        let invalid = format!(
            "verifying \"panics.rs\";\n{}",
            function.replacen(before, &format!("{header}\n"), 1)
        );
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .unwrap_or_else(|| panic!("`{before}` without its requirement must fail"));
        let rendered = format!("{error:?} {error}");
        assert!(rendered.contains(expected), "{expected}: {rendered}");
    }
}

/// A refused `assert!` names its condition, with the polarity under which
/// the call continues: `x != 0` for a panic when `x == 0`, and
/// `xs.len() > 0` for `assert!(xs.len() > 0)`, whose comparison the kernel
/// records as `xs.len() <= 0` being false.
#[test]
fn charon_refused_panic_names_its_condition() {
    let p = Project::from_fixture("design/charon-trial/panics");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    for (function, goal) in [
        (
            "fn nonzero(x: u32) -> u32 { ensures result == x; }",
            "could not show `x != 0u32`",
        ),
        (
            "fn first(xs: &[u8]) -> u8 { views *xs; ensures result == xs[0]; }",
            "could not show `xs.len() > 0u64`",
        ),
        (
            "fn same(x: u32, y: u32) -> u32 { ensures result == y; }",
            "could not show `x == y`",
        ),
    ] {
        let invalid = format!("verifying \"panics.rs\";\n{function}\n");
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .unwrap_or_else(|| panic!("`{function}` must fail"));
        let rendered = error.to_string();
        assert!(rendered.contains(goal), "{goal}: {rendered}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction takes 0.6s"]
fn charon_assert_eq_macro_checks_operands_and_preserves_caller_origin() {
    let p = Project::new("pub fn q(x: u32, y: u32) -> u32 {\n    assert_eq!(x, y);\n    x\n}\n");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let valid = "verifying \"borrow.rs\"; fn q(x: u32, y: u32) -> u32 { requires x == y; ensures result == x; }";
    ProgramVerificationSession::new_program_prepared(valid, &prepared).unwrap();
    let invalid = valid.replace("requires x == y;", "requires x != y;");
    let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("unequal inputs must reach the assertion panic");
    assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
    let error = error.to_string();
    assert!(error.contains("Rust panic"), "{error}");
    assert!(error.contains("(in q)"), "{error}");
    assert_eq!(prepared.export().logical_source, "borrow.rs");
    let caller = prepared
        .export()
        .functions
        .iter()
        .find(|f| f.name == "q")
        .unwrap();
    assert_eq!(caller.span.line, 1);
}

// The first operand of `assert_eq!` is read through the reference it held
// when it was evaluated, not the one the second operand left in its place.
#[test]
fn charon_assert_eq_operand_is_not_reread_through_a_reassigned_reference() {
    let sidecar = |requires: &str| {
        format!(
            "verifying \"borrow.rs\";\nfn t(x: i32) -> i32 {{ requires {requires}; ensures result == 2; }}"
        )
    };
    let source = |body: &str| {
        format!(
            "pub fn t(x: i32) -> i32 {{\n    let y = 2;\n    let mut p = &x;\n{body}    *p\n}}\n"
        )
    };
    // Called with 1, this panics: 1 is not 2.
    let p = Project::new(&source("    assert_eq!(*p, { p = &y; 2 });\n"));
    let error = p
        .refresh()
        .and_then(|()| p.prepared().map(|_| ()))
        .unwrap_err();
    assert!(error.contains("requires storage"), "{error}");
    // Reassigned before the assertion, it is the new reference that is read.
    let p = Project::new(&source("    p = &y;\n    assert_eq!(*p, 2);\n"));
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar("x == 1"), &p.prepared().unwrap())
        .unwrap_or_else(|error| panic!("{error:?}"));
    // The same comparison written out needs the old value to be 2.
    let p = Project::new(&source(
        "    let a = *p;\n    p = &y;\n    assert_eq!(a, 2);\n",
    ));
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar("x == 2"), &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let error = ProgramVerificationSession::new_program_prepared(&sidecar("x == 1"), &prepared)
        .map(|_| ())
        .unwrap_err()
        .report();
    assert!(error.contains("assertion left == right failed"), "{error}");
}
