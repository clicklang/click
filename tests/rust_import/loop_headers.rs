//! Frozen sources and sidecars distinguish normalization from proof-interface parity.
use super::*;

fn project(name: &str, positive: bool) -> Project {
    let p = Project::from_fixture("design/charon-trial/loop-headers");
    let sidecar = match (name, positive) {
        ("loops", true) => "loops-proof.click",
        ("loops", false) => "loops.click",
        ("sum", true) => "sum-proof.click",
        ("sum", false) => "sum.click",
        ("headers", _) => "headers.click",
        _ => panic!("unknown checkpoint"),
    };
    fs::copy(p.root.join(sidecar), p.root.join("borrow.click")).unwrap();
    p
}

#[test]
fn charon_loop_headers_import_unchanged_fixtures_and_retain_frontier_gaps() {
    assert_eq!(
        include_str!("../../design/charon-trial/loop-headers/loops.rs"),
        include_str!("../../examples/rust-loops/loops.rs")
    );
    assert_eq!(
        include_str!("../../design/charon-trial/loop-headers/loops-assignments.click"),
        include_str!("../../examples/rust-loops/loops.click")
    );
    assert_eq!(
        include_str!("../../design/charon-trial/loop-headers/sum.rs"),
        include_str!("../../examples/rust-byte-sum/sum.rs")
    );
    assert_eq!(
        include_str!("../../design/charon-trial/loop-headers/sum-proof.click"),
        include_str!("../../examples/rust-byte-sum/sum.click")
    );
    for (name, diagnostic) in [
        ("loops", "requires the execution frontier to be at a loop"),
        ("sum", "local `i` has no value at this frontier"),
    ] {
        let p = project(name, false);
        let prepared = p.prepared().unwrap();
        let error = ProgramVerificationSession::new_program_prepared(
            &fs::read_to_string(p.root.join("borrow.click")).unwrap(),
            &prepared,
        )
        .err()
        .expect("retain the numeric-frontier proof-interface gap");
        assert!(error.message().contains(diagnostic), "{error:?}");
    }
}

/// A loop phase of a Rust function is expanded by its label over the
/// prepared program, through the program entry point and through the
/// input-generic one `click expand --claim` uses: the omitted phase becomes
/// an explicit proof in the `loop` tactic, and the rewrite checks.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.4s in the parallel gate"]
fn charon_loop_phase_expands_by_label_over_the_prepared_program() {
    let p = project("loops", true);
    let prepared = p.prepared().unwrap();
    let sidecar = fs::read_to_string(p.root.join("borrow.click")).unwrap();
    let inputs = click::surface::ProgramInputs::program(&prepared);
    let count = "fn count(n: i32) -> i32 {\n    requires n >= 0;\n    ensures result == n;\n} ‸by {\n    step_until(loop(0).entry);\n    ";
    // Both phases are omitted, so the `loop` keyword names the first of
    // them, `initialize`.
    for phase in ["initialize"] {
        let label = claims::claim_prepared(
            &sidecar,
            &prepared,
            &format!("{}‸loop {{", count.replace('‸', "")),
        );
        let expanded = click::surface::expand_program_prepared_claim_source_by_label(
            &sidecar, &prepared, &label,
        )
        .unwrap_or_else(|error| panic!("{label}: {}", error.message()));
        // Both phases now retain ordinary arithmetic proofs without adding an
        // import. Keep checking that only the selected phase changes.
        let body = expanded.as_str();
        let insertion = sidecar.find("}\n}\n\nfn accumulate").unwrap();
        assert!(body.starts_with(&sidecar[..insertion]), "{expanded}");
        assert!(body.ends_with(&sidecar[insertion..]), "{expanded}");
        assert!(
            body[insertion..].starts_with(&format!("    {phase} by {{\n")),
            "{expanded}"
        );
        let generic = click::surface::expand_claim_by_label(None, &sidecar, &inputs, &label)
            .unwrap_or_else(|error| panic!("{label}: {}", error.message()));
        assert_eq!(generic.source, expanded, "{label}");
        assert_eq!(
            generic.proof_unit,
            claims::claim_prepared(&sidecar, &prepared, count.trim_end()),
            "{label}"
        );
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .unwrap_or_else(|error| panic!("{label}: {}\n{expanded}", error.message()));
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn charon_loop_headers_check_real_guards_final_assignments_and_false_claims() {
    for name in ["loops", "sum", "headers"] {
        let p = project(name, true);
        let prepared = p.prepared().unwrap();
        let sidecar = fs::read_to_string(p.root.join("borrow.click")).unwrap();
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
        for (before, after) in [
            ("ensures result == n;", "ensures result == 0;"),
            ("ensures result == bytes.len();", "ensures result == 0u64;"),
            (
                "ensures to_integer(result) == old(prefix(bytes, bytes.len() as uint32 as int32));",
                "ensures to_integer(result) == old(prefix(bytes, bytes.len() as uint32 as int32)) + 1;",
            ),
        ] {
            let invalid = sidecar.replace(before, after);
            if invalid != sidecar {
                assert!(
                    ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err()
                );
            }
        }
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 15 s, over the gate's per-test budget (2026-10-06)"]
fn charon_loop_headers_tools_recheck_expanded_certificates() {
    for (name, claims) in [
        (
            "loops",
            &[
                "fn count(n: i32) -> i32 {\n    requires n >= 0;\n    ensures result == n;\n} ‸by {",
                "fn accumulate(n: i32, value: i32) -> i32 {\n    requires n >= 0;\n    requires value == 1;\n    ensures result == n;\n} ‸by {",
                "ensures result == bytes.len();\n} ‸by {",
            ][..],
        ),
        (
            "sum",
            &["ensures result == old(prefix(bytes, bytes.len()));\n} ‸by {"][..],
        ),
        (
            "headers",
            &[
                "fn final_header(bytes: &[u8]) -> usize {\n    requires bytes.len() <= 2147483647u64;\n    ensures result == bytes.len();\n} ‸by {",
                "fn negated(bytes: &[u8]) -> usize {\n    requires bytes.len() <= 2147483647u64;\n    ensures result == bytes.len();\n} ‸by {",
            ][..],
        ),
    ] {
        let p = project(name, true);
        for command in ["profile", "audit"] {
            assert_cli(&p, &[command]);
        }
        for claim in claims {
            assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
        }
        assert_cli(&p, &["verify"]);
    }
}

#[test]
#[ignore = "requires the pinned live Charon/compiler; scripts/check.sh --charon-live"]
fn charon_loop_headers_live_refresh_and_effectful_header_rejections() {
    for name in ["loops", "sum", "headers"] {
        let p = project(name, true);
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        ProgramVerificationSession::new_program_prepared(
            &fs::read_to_string(p.root.join("borrow.click")).unwrap(),
            &prepared,
        )
        .unwrap();
        if name == "loops" {
            let original = fs::read_to_string(p.root.join("loops.rs")).unwrap();
            // Add an unrelated compiler local without editing the frozen fixture.
            fs::write(
                p.root.join("loops.rs"),
                original.replacen("let mut i = 0;", "let unrelated = n; let mut i = 0;", 1),
            )
            .unwrap();
            p.refresh().unwrap();
            let prepared = p.prepared().unwrap();
            let sidecar = assignment_frontier_sidecar();
            ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
            fs::write(p.root.join("loops.rs"), original).unwrap();
            p.refresh().unwrap();
        }
        if name == "sum" {
            let original = fs::read_to_string(p.root.join("sum.rs")).unwrap();
            fs::write(
                p.root.join("sum.rs"),
                original.replacen(
                    "let mut total = 0i32;",
                    "let unrelated = bytes.len(); let mut total = 0i32;",
                    1,
                ),
            )
            .unwrap();
            p.refresh().unwrap();
            let prepared = p.prepared().unwrap();
            ProgramVerificationSession::new_program_prepared(
                &fs::read_to_string(p.root.join("borrow.click")).unwrap(),
                &prepared,
            )
            .unwrap();
        }
        if name != "headers" {
            continue;
        }
        for (source, diagnostic) in [
            (
                "pub fn bad(value: &i32) { while *value > 0 {} }",
                "pure scalar copies",
            ),
            (
                "pub fn guard(n: i32)->bool { n > 0 } pub fn bad(n: i32) { while guard(n) {} }",
                "conditional while header",
            ),
            (
                "pub fn bad(n: i32) { let mut i=0; while i<n+1 { i+=1; } }",
                "pure scalar copies",
            ),
        ] {
            fs::remove_file(p.artifact("headers.rs")).unwrap();
            fs::write(p.root.join("headers.rs"), source).unwrap();
            let error = p.refresh().unwrap_err();
            assert!(error.contains(diagnostic), "{error}");
            assert!(!p.artifact("headers.rs").exists());
            fs::write(
                p.root.join("headers.rs"),
                include_str!("../../design/charon-trial/loop-headers/headers.rs"),
            )
            .unwrap();
            p.refresh().unwrap();
        }
    }
}

fn assignment_frontier_sidecar() -> &'static str {
    include_str!("../../design/charon-trial/loop-headers/loops-assignments.click")
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 7s in the parallel gate"]
fn charon_assignment_frontiers_select_source_locals_and_recheck_tools() {
    let p = project("loops", true);
    let sidecar = assignment_frontier_sidecar();
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    for (from, to) in [
        ("assignment(i, 0)", "assignment(absent, 0)"),
        ("have i == 0", "have i == 1"),
    ] {
        assert!(
            ProgramVerificationSession::new_program_prepared(&sidecar.replace(from, to), &prepared)
                .is_err()
        );
    }
    for command in ["profile", "audit"] {
        assert_cli(&p, &[command]);
    }
    for claim in [
        "fn count(n: i32) -> i32 {\n    requires n >= 0;\n    ensures result == n;\n} ‸by {",
        "fn accumulate(n: i32, value: i32) -> i32 {\n    requires n >= 0;\n    requires value == 1;\n    ensures result == n;\n} ‸by {",
        "ensures result == bytes.len();\n} ‸by {",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
