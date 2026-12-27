use super::*;

/// Every fact about a vector in a struct's field is written so that it lowers
/// back. Elaboration refused `log.entries` as an algebraic value where the
/// raised read gives the field's type only in its load.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn facts_about_a_vector_in_a_struct_field_round_trip() {
    check_vector_round_trip("design/charon-trial/vector-fields", "fields.click");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn optional_vector_writebacks_round_trip_on_hit_and_miss() {
    let records = check_vector_round_trip("design/charon-trial/optional-loans", "slots.click");
    // Both paths restore the vector with a match over the optional loan.
    // The length equalities alone would not exercise the payload read.
    let writebacks = records
        .lines()
        .filter_map(|line| line.split('\t').nth(6))
        .filter(|fact| fact.contains("Vec::get_mut::on_expiry") && fact.contains("== match"))
        .count();
    assert!(writebacks >= 2, "{records}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn conditional_vector_loan_resources_keep_their_boolean_arguments() {
    let records = check_vector_round_trip("design/charon-trial/conditional-loans", "pick.click");
    for resource in ["at_front", "at_back", "untouched"] {
        let prefix = format!("contains({resource}<");
        assert!(
            records
                .lines()
                .filter_map(|line| line.split('\t').nth(6))
                .any(|fact| fact.starts_with(&prefix)),
            "missing containment for {resource}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn iterator_loop_results_keep_their_boolean_type() {
    let records = check_vector_round_trip("design/charon-trial/iterator-loans", "slots.click");
    // Both loop proofs introduce the false case for the returned flag.
    // A comparison with the byte zero cannot be read back as a Bool.
    let cases = records
        .lines()
        .filter(|line| line.split('\t').nth(6) == Some("result == 0"))
        .count();
    assert!(cases >= 2, "missing iterator exit cases");
}

#[cfg(not(feature = "fast-gate"))]
fn check_vector_round_trip(directory: &str, sidecar: &str) -> String {
    let p = Project::from_fixture(directory);
    // `Project::cli` leaves audits out unless the whole nightly suite runs.
    let output = Command::new(env!("CARGO_BIN_EXE_click"))
        .args(["audit", "raise-lower", "--records"])
        .arg(p.root.join("records"))
        .arg(p.root.join(sidecar))
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    // The audit reports a failing fact without failing, and also succeeds
    // when a proof does not verify and it checks nothing.
    assert!(!report.contains("did not verify"), "{report}");
    assert!(!report.contains(" of 0 facts checked"), "{report}");
    assert!(report.contains("audit: 0 failing of "), "{report}");
    fs::read_to_string(p.root.join("records/raise-lower.tsv")).unwrap()
}
