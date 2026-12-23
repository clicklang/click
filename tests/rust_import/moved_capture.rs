use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/moved-capture/capture.click");

/// A `move` closure keeps the value it copied where the source writes it,
/// not the one its variable holds when the closure is passed as `&dyn Fn`.
#[test]
fn charon_move_closure_captures_before_a_later_assignment() {
    let p = Project::from_fixture("design/charon-trial/moved-capture");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // The claims that hold if the closure reads the variable when it is passed.
    let invalid = SIDECAR
        .replacen("amount: 5", "amount: 1", 1)
        .replacen("result == 15;", "result == 11;", 1)
        .replacen("result == 16;", "result == 12;", 1);
    let error = verify_rust_function(&invalid, &prepared, "moved_capture::reassigned_capture")
        .expect_err("a capture read at the cast must fail");
    let rendered = format!("{error:?} {error}");
    assert!(rendered.contains("{ amount: 1 }"), "{rendered}");
}
