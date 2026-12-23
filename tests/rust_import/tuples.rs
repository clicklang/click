use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/tuples/tuples.click");

fn prepared_tuples() -> click::languages::rust::PreparedRustImport {
    let p = Project::from_fixture("design/charon-trial/tuples");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p.prepared().unwrap()
}

#[test]
fn charon_tuple_projections_supply_arithmetic_types() {
    let source = r#"verifying "tuples.rs";

function choose<T>(a: T, b: T) -> T { a }

fn swap(p: (u32, u32)) -> (u32, u32) {
    ensures type_of(choose(p.1 + 1, p.0)) == type(uint32);
    ensures type_of(choose(p.0, p.1 + 1)) == type(uint32);
    ensures type_of((p.1, p.0)) == type((uint32, uint32));
    ensures result == (p.1 + 0, p.0 + 0);
}"#;
    verify_rust_function(source, &prepared_tuples(), "swap").unwrap();
}

/// A Rust tuple is a value of Click's tuple datatype (`design/tuples.md`,
/// step T2): a body builds, copies, destructures and projects one, holds a
/// shared reference to an integer in one, a `fn` takes and returns one, and a contract names it with `(a, b)` and `t.0`.
/// Each changed claim fails.
#[test]
fn charon_tuple_values_are_click_tuples() {
    let prepared = prepared_tuples();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, function) in [
        (
            "ensures result == (p.1, p.0);",
            "ensures result == (p.0, p.1);",
            "swap",
        ),
        ("ensures result == p.0;", "ensures result == 0u32;", "first"),
        ("ensures result.1 == y;", "ensures result.1 == x;", "pair"),
        ("ensures result >= p.1;", "ensures result > p.1;", "larger"),
        (
            "ensures flag implies result == x;",
            "ensures flag implies result == 0u8;",
            "kept",
        ),
        (
            "ensures result == xs[k];",
            "ensures result == xs[0];",
            "indexed",
        ),
        (
            "ensures result == x;\n}",
            "ensures result == 0u32;\n}",
            "held",
        ),
    ] {
        assert!(SIDECAR.contains(before), "{before}");
        let invalid = SIDECAR.replacen(before, after, 1);
        let error = verify_rust_function(&invalid, &prepared, function)
            .err()
            .unwrap_or_else(|| panic!("`{before}` -> `{after}` must fail"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{error:?}"
        );
    }
}
