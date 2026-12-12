use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/impl-fn/closure.click");

fn impl_fn_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/impl-fn");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p
}

// An `impl Fn` or `<F: Fn>` parameter is a callable value as `&dyn Fn` is.
// A closure passed for it carries its contract fixed to its captures, a
// capture-free closure and a function item are their functions' addresses,
// and a callee's contract requirement is answered by refinement.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5.9s in the parallel gate"]
fn charon_impl_fn_arguments_meet_named_contracts() {
    let p = impl_fn_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // Keep the original full positive check. Select complete function
    // proofs for local failures; declaration/interface boundary cases
    // retain their original whole-module checks.
    for (head, before, after, expected) in [
        // A capturing closure's contract weaker than the one required.
        (
            Some("fn impl_fn::caller("),
            "    ensures result == y + k;\n}\n\nfn impl_fn::caller(",
            "    ensures result >= y;\n}\n\nfn impl_fn::caller(",
            "precondition clause 1 of",
        ),
        // A function item passed for `impl Fn` that does not meet its contract.
        (
            Some("fn impl_fn::named("),
            "fn impl_fn::inc(y: i32) -> i32 {\n    requires 0 <= y and y <= 2000;\n    ensures result == y + 1;",
            "fn impl_fn::inc(y: i32) -> i32 {\n    requires 0 <= y and y <= 2000;\n    ensures result >= y;",
            "does not satisfy named contract `Increments`",
        ),
        // A call through a callable with no contract.
        (
            Some("fn impl_fn::both("),
            "    requires Increments(g);\n",
            "",
            "cannot verify call through function pointer",
        ),
        // A false closure contract.
        (
            Some("fn impl_fn::twice.statement(0).call(0).argument(0)("),
            "    ensures result == y + k;\n}\n\nfn impl_fn::twice.statement(0).call(0).argument(1)",
            "    ensures result == y + k + 1;\n}\n\nfn impl_fn::twice.statement(0).call(0).argument(1)",
            "(in impl_fn::twice.statement(0).call(0).argument(0))",
        ),
        // A type parameter's bound must be the source's.
        (
            None,
            "fn impl_fn::apply<F: Fn(i32) -> i32>(f: F,",
            "fn impl_fn::apply<F: Fn(i32) -> u32>(f: F,",
            "contract `Increments` expects int32 (*)(int32), got uint32 (*)(int32)",
        ),
    ] {
        let invalid = SIDECAR.replacen(before, after, 1);
        assert_ne!(invalid, SIDECAR, "{before}");
        let error = if let Some(head) = head {
            verify_rust_proof_after(&invalid, &prepared, head)
                .expect_err("a callable without the contract its use needs must fail")
        } else {
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
                .err()
                .expect("a callable without the contract its use needs must fail")
        };
        let rendered = format!("{error:?} {error}");
        assert!(rendered.contains(expected), "{rendered}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 11.9s in the parallel gate"]
fn charon_impl_fn_tools_recheck_expanded_certificates() {
    let p = impl_fn_project();
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "requires Increments(f);\n    requires 0 <= x and x <= 2000;\n    ‸ensures result == x + 1;",
        "fn impl_fn::named(x: i32) -> i32 {\n    requires 0 <= x and x <= 2000;\n    ‸ensures result == x + 1;",
        "fn impl_fn::twice(k: i32, x: i32) -> i32 {\n    requires 0 <= k and k <= 1000;\n    requires 0 <= x and x <= 1000;\n    ‸ensures result == x + k + 1;",
        "fn impl_fn::both(f: impl Fn(i32) -> i32, g: impl Fn(i32) -> i32, x: i32, k: i32) -> i32 {\n    requires Adds(f, { amount: k });\n    requires Increments(g);\n    requires 0 <= x and x <= 1000;\n    requires 0 <= k and k <= 1000;\n    ‸ensures result == x + k + 1;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
