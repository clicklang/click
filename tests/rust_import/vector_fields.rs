use super::*;

/// Every fact about a vector in a struct's field is written so that it lowers
/// back. Elaboration refused `log.entries` as an algebraic value where the
/// raised read gives the field's type only in its load.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn facts_about_a_vector_in_a_struct_field_round_trip() {
    let p = Project::from_fixture("design/charon-trial/vector-fields");
    // `Project::cli` leaves audits out unless the whole nightly suite runs.
    let output = Command::new(env!("CARGO_BIN_EXE_click"))
        .args(["audit", "raise-lower", "--records"])
        .arg(p.root.join("records"))
        .arg(p.root.join("fields.click"))
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    // The audit reports a failing fact without failing, and also succeeds
    // when a proof does not verify and it checks nothing.
    assert!(!report.contains("did not verify"), "{report}");
    assert!(!report.contains(" of 0 facts checked"), "{report}");
    assert!(report.contains("audit: 0 failing of "), "{report}");
}
