use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/core-methods/methods.click");

fn core_methods() -> click::languages::rust::PreparedRustImport {
    let p = Project::from_fixture("design/charon-trial/core-methods");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p.prepared().unwrap()
}

/// A call of a Rust core method calls an external function whose contract
/// the library supplies, stating an integer method's result with the
/// library's function of the same path and `swap`'s effect on its slice:
/// claims written with `u32::min(a, b)` verify, and each definition is
/// Rust's at the edge of its type.
#[test]
fn charon_core_methods_verify_against_their_library_contracts() {
    let prepared = core_methods();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // Reject `min` returning `max` on distinct concrete inputs, rather than
    // searching for the false equality over arbitrary integers. The successful
    // companion checks both the actual return and the expected maximum, so a
    // broken call or library definition cannot satisfy the rejection check.
    let witness = r#"import click::rust::u32;
verifying "methods.rs";
fn smaller(a: u32, b: u32) -> u32 {
    requires a == 1u32 and b == 2u32;
    ensures result == 1u32;
    ensures u32::max(a, b) == 2u32;
} by {
    step_until(function.exit);
    reveal(u32::min(a, b));
    reveal(u32::max(a, b));
}"#;
    let (verified, work) = click::instrumentation::measure_deterministic_work(|| {
        ProgramVerificationSession::new_program_prepared(witness, &prepared)
    });
    verified.unwrap_or_else(|error| panic!("{error:?}"));
    assert!(
        work < 250_000,
        "concrete min/max witness searched unrelated retained_states: {work} units"
    );
    let invalid = witness.replace("ensures result == 1u32;", "ensures result == 2u32;");
    assert_ne!(witness, invalid);
    let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("`smaller(1, 2)` returning 2 must fail");
    assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
    let rendered = format!("{error:?} {error}");
    assert!(rendered.contains("smaller"), "{rendered}");
    assert!(
        !rendered.contains("budget exhausted") && !rendered.contains("work budget"),
        "{rendered}"
    );
    // A sidecar names the library function only after importing its module.
    let unimported = SIDECAR.replacen("import click::rust::u32;\n", "", 1);
    assert!(ProgramVerificationSession::new_program_prepared(&unimported, &prepared).is_err());
}

/// A wrong claim about an integer or `Option` method's result is refused.
#[test]
fn charon_core_methods_refuse_wrong_results() {
    refuse_mutations(&[
        // The product of two u32 values can overflow.
        (
            "    ensures result == u32::checked_mul(a, b);\n",
            "    ensures result == Option<u32>::Some(a * b);\n",
            "product",
        ),
        // A sum that fits is `Some`, never `None`.
        (
            "    have u32::checked_add(a, b) == Option<u32>::Some(a + b) by {\n",
            "    have u32::checked_add(a, b) == Option<u32>::None by {\n",
            "clamp_add",
        ),
        // `unwrap_or` of `None` is the default.
        (
            "    ensures o == Option<u32>::None implies result == 7u32;\n",
            "    ensures o == Option<u32>::None implies result == 0u32;\n",
            "or_default",
        ),
        // `i8::wrapping_add` wraps to the minimum, not to the maximum.
        (
            "    ensures i8::wrapping_add(127i8, 1i8) == -128i8 by {\n",
            "    ensures i8::wrapping_add(127i8, 1i8) == 127i8 by {\n",
            "i8_wrapping_add_wraps",
        ),
    ]);
}

/// A `swap` index not shown in bounds is refused, and so is a wrong claim
/// about the element it moves.
#[test]
fn charon_core_methods_refuse_wrong_swaps() {
    refuse_mutations(&[
        // `swap` requires its second index in bounds.
        ("    requires b < xs.len();\n", "", "precondition clause 3"),
        // The second element receives the first, not itself.
        (
            "    ensures xs[b] == old(xs[a]);\n",
            "    ensures xs[b] == old(xs[b]);\n",
            "exchange",
        ),
    ]);
}

/// Replaces each first text by the second in the one item that holds it, and
/// checks that the item is refused with an error naming the third.
fn refuse_mutations(mutations: &[(&str, &str, &str)]) {
    let prepared = core_methods();
    let imports = SIDECAR
        .lines()
        .take_while(|line| line.starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    for &(before, after, expected) in mutations {
        // Only the item that holds the change is verified again.
        let item = SIDECAR
            .split("\nfn ")
            .flat_map(|chunk| chunk.split("\ntheorem "))
            .skip(1)
            .find(|item| item.contains(before))
            .unwrap_or_else(|| panic!("{before}"));
        let keyword = if SIDECAR.contains(&format!("\ntheorem {}", item.lines().next().unwrap())) {
            "theorem"
        } else {
            "fn"
        };
        let invalid = format!(
            "{imports}\nverifying \"methods.rs\";\n{keyword} {}",
            item.replacen(before, after, 1)
        );
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .unwrap_or_else(|| panic!("`{before}` -> `{after}` must fail"));
        let rendered = format!("{error:?} {error}");
        assert!(rendered.contains(expected), "{expected}: {rendered}");
    }
}

/// The generic body has no Copy bound. The transfer moves an arbitrary
/// option out of the source slot and leaves no second owner behind.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust generic swap with owned payloads"]
fn charon_mem_swap_exchanges_owners_once() {
    let source = include_str!("../../design/charon-trial/generic-swap/swap.click");
    let p = Project::from_fixture("design/charon-trial/generic-swap");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (from, to, head, expected) in [
        (
            "owns *right;",
            "views *right;",
            "fn swaps::swap<",
            "write ownership required",
        ),
        (
            "    ensures result == value;",
            "    owns Option<Box<T>>(value);\n    produces Option<Box<T>>(result);\n    ensures result == value;",
            "fn swaps::transfer<",
            "must return",
        ),
    ] {
        let changed = source.replacen(from, to, 1);
        assert_ne!(source, changed);
        let error = verify_rust_proof_after(&changed, &prepared, head)
            .expect_err("an invalid swap contract");
        let report = error.report();
        assert!(report.contains(expected), "{report}");
    }
}
