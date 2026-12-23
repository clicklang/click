use super::*;

const SIDECAR: &str =
    include_str!("../../design/charon-trial/expression-temporaries/temporaries.click");

/// A value no one reads, or that only an `expect` message holds, is still
/// evaluated, so its panic checks are owed; and
/// an argument keeps the slice it borrowed when a later argument assigns the
/// variable again. Each changed claim drops a check's requirement or names
/// the later slice.
#[test]
fn charon_expression_temporaries_keep_their_checks_and_values() {
    let p = Project::from_fixture("design/charon-trial/expression-temporaries");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (function, before, after) in [
        ("discarded_quotient", "    requires b > 0u32;\n", ""),
        ("discarded_values", "    requires a < 5u32;\n", ""),
        ("discarded_values", "    requires b < a;\n", ""),
        ("discarded_values", "    requires xs.len() > 0u64;\n", ""),
        (
            "discarded_in_a_loop",
            "requires n <= 5u32;",
            "requires n <= 6u32;",
        ),
        ("checked_message", "    requires b <= a;\n", ""),
        (
            "reassigned_argument",
            "result == xs[0];",
            "result == ys[0];",
        ),
    ] {
        let (rest, contract) = SIDECAR.split_once(&format!("fn {function}(")).unwrap();
        let changed = contract.replacen(before, after, 1);
        assert_ne!(contract, changed, "{function}: {before}");
        let invalid = format!("{rest}fn {function}({changed}");
        let error = verify_rust_function(&invalid, &prepared, function)
            .err()
            .unwrap_or_else(|| panic!("{function}: false claim must fail"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{function}: {error}"
        );
    }
}
