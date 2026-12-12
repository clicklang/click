use super::*;

#[test]
fn post_execution_fold_body_proofs_expand_and_retain() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("mdtests/fold_by_after_execute_checks_body.md");
    let markdown = std::fs::read_to_string(&path).unwrap();
    let fixture = crate::cli::parse_mdtest(&path, &markdown).unwrap();
    let source = fixture.click_source.as_deref().unwrap();
    let sources = fixture
        .c_sources
        .iter()
        .map(|(name, text)| (name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    let expanded =
        expand_c_claim_source(source, &sources, "probe", ContractProofClaim::Grouped).unwrap();
    verify_c_sources(&expanded, &sources).unwrap();
    let invalid = source.replace("by { close(); }", "by { have n < 0 by close(); close(); }");
    assert!(verify_c_sources(&invalid, &sources).is_err());
    let (session, _) = ProgramVerificationSession::new(source, &sources).unwrap();
    let position =
        expansion::position_at_offset(&expanded, expanded.find("ensures result").unwrap());
    session
        .verify_at(&expanded, position.line, position.column)
        .unwrap();
    let position = expansion::position_at_offset(&invalid, invalid.find("ensures result").unwrap());
    assert!(
        session
            .verify_at(&invalid, position.line, position.column)
            .is_err()
    );
}

/// Unfolding a fold function puts the last index into the body's written
/// comparison. `k == 0` over an `int32` index becomes the native
/// `(hi - 1) == 0`, the comparison its spelling lowers to, never the Integer
/// comparison of its observations, which no spelling lowers to.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verifies a nightly mdtest (3.9s) under the audit"]
fn an_unfolded_fold_body_comparison_stays_native() {
    let (source, _) = super::expansion_tests::mdtest_sources(
        "mdtests/fold_function_is_nonnegative_by_induction.md",
    );
    let lines = crate::surface::proof::capture_raise_lower_audit(|| {
        verify_click_theorems(&source).unwrap();
    });
    // Fields: outcome, role, kind, claim, tactic, origin, raised spelling.
    let unfolded = lines
        .iter()
        .map(|line| line.split('\t').collect::<Vec<_>>())
        .filter(|fields| {
            (fields.get(1) == Some(&"fact") && fields.get(4) == Some(&"apply"))
                || (fields.get(1) == Some(&"goal") && fields.get(4) == Some(&"rewrite"))
        })
        .filter(|fields| {
            fields
                .get(6)
                .is_some_and(|raised| raised.contains("to_integer(hi - 1) == 0"))
        })
        .collect::<Vec<_>>();
    assert!(
        !unfolded.is_empty(),
        "unfold substitutes the last index: {lines:#?}"
    );
    assert!(
        unfolded.iter().all(|fields| fields[0] == "same"),
        "the unfolded body comparison round-trips: {unfolded:#?}"
    );
    let differing = lines
        .iter()
        .filter(|line| line.split('\t').next() != Some("same"))
        .collect::<Vec<_>>();
    assert!(
        differing.is_empty(),
        "every record round-trips: {differing:#?}"
    );
}
