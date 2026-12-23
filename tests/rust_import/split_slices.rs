use super::*;

fn project(name: &str) -> Project {
    let p = Project::from_fixture("design/charon-trial/split-slices");
    fs::copy(
        p.root.join(format!("{name}.click")),
        p.root.join("borrow.click"),
    )
    .unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.1s in the parallel gate"]
fn charon_split_at_empty_endpoints_and_full_width_lengths() {
    let p = project("split");
    let prepared = p.prepared().unwrap();
    for claim in [
        include_str!("../../design/charon-trial/split-slices/empty.click"),
        include_str!("../../design/charon-trial/split-slices/endpoints.click"),
    ] {
        ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
        assert!(
            ProgramVerificationSession::new_program_prepared(
                &claim.replace("result == 0u64", "result == 1u64"),
                &prepared
            )
            .is_err()
        );
    }
    for (length, mid) in [
        (0u64, 0u64),
        (4, 0),
        (4, 4),
        (2147483647, 2147483647),
        (4294967296, 1),
        (u64::MAX, 0),
    ] {
        let claim = format!(
            "verifying \"split.rs\"; fn right_length(bytes: &[u8], mid: usize) -> usize {{ requires bytes.len() == {length}u64; requires mid == {mid}u64; ensures result == {}u64; }}",
            length - mid
        );
        ProgramVerificationSession::new_program_prepared(&claim, &prepared).unwrap();
    }
    for claim in [
        "verifying \"split.rs\"; fn left_length(bytes: &[u8], mid: usize) -> usize { requires bytes.len() == 0u64; requires mid == 1u64; ensures result == 1u64; }",
        "verifying \"split.rs\"; fn left_first(bytes: &[u8], mid: usize) -> u8 { requires bytes.len() == 0u64; requires mid == 0u64; ensures result == 0; }",
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(claim, &prepared).is_err());
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
fn charon_split_at_original_tools_agree() {
    let p = project("split");
    for command in ["verify", "profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 3s in the parallel gate"]
fn charon_split_at_copy_tools_and_expansion_agree() {
    let p = project("copies");
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "fn copy_right(bytes: &[u8], mid: usize) -> usize {\n    requires mid <= bytes.len();\n    requires mid <= 2147483647u64;\n    ‸ensures result == bytes.len() - mid;",
        "ensures result == 0u64;",
        "fn collision(bytes: &[u8], mid: usize) -> usize {\n    requires mid <= bytes.len();\n    requires mid <= 2147483647u64;\n    ‸ensures result == bytes.len() - mid;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
fn expand_original(claim: &str) {
    let p = project("split");
    assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    assert_cli(&p, &["verify"]);
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 3s in the parallel gate; charon_split_at_original_tools_agree reaches the same code"]
fn charon_split_at_expand_left_length() {
    expand_original("ensures result == mid;");
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 4s in the parallel gate; charon_split_at_original_tools_agree reaches the same code"]
fn charon_split_at_expand_right_length() {
    expand_original("ensures result == bytes.len() - mid;");
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 3s in the parallel gate; charon_split_at_original_tools_agree reaches the same code"]
fn charon_split_at_expand_left_first() {
    expand_original("ensures result == bytes[0];");
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 4s in the parallel gate; charon_split_at_original_tools_agree reaches the same code"]
fn charon_split_at_expand_right_first() {
    expand_original("ensures result == bytes[mid];");
}

#[test]
#[ignore = "requires the pinned live Charon/compiler; scripts/check.sh --charon-live"]
fn charon_split_at_live_refresh_and_rejected_non_integer_pairs() {
    for name in ["split", "copies", "mutable", "retained", "widths"] {
        let p = project(name);
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        ProgramVerificationSession::new_program_prepared(
            &fs::read_to_string(p.root.join("borrow.click")).unwrap(),
            &prepared,
        )
        .unwrap();
        for source in [
            "pub fn bad(values: &mut [bool], mid:usize)->usize { let pair=values.split_at_mut(mid); pair.0.len() }",
            "pub fn bad(values: &[bool], mid:usize)->usize { let pair=values.split_at(mid); pair.0.len() }",
        ] {
            fs::write(p.root.join(format!("{name}.rs")), source).unwrap();
            let artifact = fs::read(p.artifact(&format!("{name}.rs"))).unwrap();
            let lock = fs::read(p.lock_file()).unwrap();
            assert!(p.refresh().is_err());
            assert_eq!(
                fs::read(p.artifact(&format!("{name}.rs"))).unwrap(),
                artifact
            );
            assert_eq!(fs::read(p.lock_file()).unwrap(), lock);
        }
    }
}

/// A function returns the pair of halves whole, and its contract states it
/// as the library's `slice::split_at<T>` does.
#[test]
#[ignore = "requires the pinned live Charon/compiler; scripts/check.sh --charon-live"]
fn charon_split_at_live_returned_pair() {
    let p = project("split");
    let source =
        "pub fn halves(bytes: &[u8], mid: usize) -> (&[u8], &[u8]) { bytes.split_at(mid) }";
    let claim = "verifying \"split.rs\"; fn halves(bytes: &[u8], mid: usize) -> (&[u8], &[u8]) { requires mid <= bytes.len(); ensures result == (bytes[..mid], bytes[mid..]); }";
    fs::write(p.root.join("split.rs"), source).unwrap();
    fs::write(p.root.join("borrow.click"), claim).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(claim, &prepared)
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    for incorrect in [
        claim.replace("requires mid <= bytes.len(); ", ""),
        claim.replace(
            "(bytes[..mid], bytes[mid..])",
            "(bytes[mid..], bytes[..mid])",
        ),
    ] {
        assert!(
            ProgramVerificationSession::new_program_prepared(&incorrect, &prepared).is_err(),
            "{incorrect}"
        );
    }
}

/// A retained pair's halves are its components wherever they are read: a
/// length or element of each shared or mutable half, through the reborrow
/// or index temporary rustc copies the component into, a write through a
/// mutable half, and the left half's byte after lending the right half to a
/// callee (`design/tuples.md`, step T3). Each changed claim fails.
#[test]
fn charon_split_at_retained_pair_reads_and_writes_its_halves() {
    const CLAIM: &str = include_str!("../../design/charon-trial/split-slices/retained.click");
    let prepared = project("retained").prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CLAIM, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, function) in [
        (
            "requires mid < bytes.len();\n    ensures result == bytes[mid];",
            "requires mid < bytes.len();\n    ensures result == bytes[0];",
            "shared_right_first",
        ),
        (
            "ensures result == mid;\n}\n\nfn mutable_right_length",
            "ensures result == bytes.len();\n}\n\nfn mutable_right_length",
            "mutable_left_length",
        ),
        (
            "owns *bytes;\n    ensures result == bytes[mid];",
            "owns *bytes;\n    ensures result == bytes[0];",
            "mutable_right_first",
        ),
        (
            "ensures bytes[mid] == 7;",
            "ensures bytes[mid] == 8;",
            "mutable_write_right",
        ),
        (
            "ensures result == old(bytes[0]);",
            "ensures result == old(bytes[mid]);",
            "lend_retained_right",
        ),
    ] {
        assert_eq!(CLAIM.matches(before).count(), 1, "{before}");
        let invalid = CLAIM.replacen(before, after, 1);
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

#[test]
fn qualified_slice_projections_keep_the_shadowing_local() {
    let p = gate_fixtures::project(
        "shadowed-split",
        "pub fn head(bytes: &[u8]) -> usize {\n    let (bytes, _rest) = bytes.split_at(2);\n    bytes.len()\n}\n",
    );
    let prepared = p.prepared().unwrap();
    let claim = r#"verifying "borrow.rs";
fn head(bytes: &[u8]) -> usize {
    requires bytes.len() == 5u64;
    ensures result == 2u64;
} by {
    step_until(statement(1).entry);
    have "borrow.rs"::head.local(0).len() == 2u64;
    have "borrow.rs"::head.local(0).as_ptr() == bytes.as_ptr();
    step_until(function.exit);
    close();
}
"#;
    ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
    let wrong = claim.replace("local(0).len() == 2u64", "local(0).len() == 5u64");
    let error = ProgramVerificationSession::new_program_prepared(&wrong, &prepared)
        .err()
        .expect("the local has length two, only the parameter has length five");
    assert!(error.report().contains("could not establish"), "{error:?}");
}

/// A theorem argument names the binding its spelling resolves to where the
/// theorem is applied, as a goal does: after `let (bytes, _rest) =
/// bytes.split_at(2)`, `bytes.len()` is the local's length, 2, never the
/// parameter's. The obligation `n <= 2` holds only for the local; `n <= 1`
/// holds for neither and is refused as an unproved obligation stated in
/// the same spelling.
#[test]
fn a_theorem_argument_names_the_local_that_shadows_a_slice_parameter() {
    let p = gate_fixtures::project(
        "shadowed-split",
        "pub fn head(bytes: &[u8]) -> usize {\n    let (bytes, _rest) = bytes.split_at(2);\n    bytes.len()\n}\n",
    );
    let claim = |bound: u64| {
        format!(
            "verifying \"borrow.rs\";\n\
             theorem small(n: uint64) {{ requires to_integer(n) <= {bound}; ensures n <= {bound}u64 by close(); }}\n\
             fn head(bytes: &[u8]) -> usize {{\n    requires 2u64 <= bytes.len();\n    requires bytes.len() <= 9u64;\n    ensures true;\n}} by {{\n    \
             step_until(statement(1).entry);\n    apply(small(bytes.len()));\n    step_until(function.exit);\n}}\n"
        )
    };
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&claim(2), &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let error = ProgramVerificationSession::new_program_prepared(&claim(1), &prepared)
        .err()
        .expect("the local's length is 2, which `n <= 1` excludes");
    let rendered = format!("{error:?} {error}");
    assert!(
        rendered.contains("unproved obligation")
            && rendered.contains("to_integer(program::bytes.len()) <= 1"),
        "{rendered}"
    );
}

/// A theorem's parameter names the theorem's argument inside its clauses,
/// even when the program has a live local of the same spelling where the
/// theorem is applied: after `let (bytes, _rest) = bytes.split_at(2)`,
/// `apply(sum_empty(bytes.as_ptr()))` for `theorem sum_empty(bytes:
/// uint8[])` adds `sum(bytes.as_ptr(), 0u64) == 0` about the argument, the
/// same term the goal's `sum(bytes.as_ptr(), 0u64)` names, so `rewrite`
/// finds it as an exact fact. A parameter spelled differently is the
/// control.
#[test]
fn a_theorem_parameter_is_not_captured_by_a_program_local_of_its_spelling() {
    let p = gate_fixtures::project(
        "shadowed-split",
        "pub fn head(bytes: &[u8]) -> usize {\n    let (bytes, _rest) = bytes.split_at(2);\n    bytes.len()\n}\n",
    );
    let claim = |parameter: &str| {
        format!(
            "verifying \"borrow.rs\";\n\
             function sum(b: uint8[], end: uint64) -> Integer {{ (0..end).fold(0, |acc, k| {{ acc + to_integer(b[k]) }}) }}\n\
             theorem sum_empty({parameter}: uint8[]) {{ ensures sum({parameter}, 0u64) == 0 by {{ reveal(sum({parameter}, 0u64)); close(); }} }}\n\
             fn head(bytes: &[u8]) -> usize {{\n    requires 2u64 <= bytes.len();\n    requires bytes.len() <= 9u64;\n    ensures true;\n}} by {{\n    \
             step_until(statement(1).entry);\n    \
             have sum(bytes.as_ptr(), 0u64) + 1 == 1 by {{ apply(sum_empty(bytes.as_ptr())); rewrite(sum(bytes.as_ptr(), 0u64), 0); deduce(); }}\n    \
             step_until(function.exit);\n}}\n"
        )
    };
    let prepared = p.prepared().unwrap();
    for parameter in ["b", "bytes"] {
        ProgramVerificationSession::new_program_prepared(&claim(parameter), &prepared)
            .unwrap_or_else(|error| panic!("parameter `{parameter}`: {error:?}"));
    }
}

/// Where `let (bytes, _rest) = bytes.split_at(2)` is live, `bytes` reads the
/// local, so a report names the parameter's length `old(bytes.len())`, the
/// spelling that lowers back to it there: the goal of a false `have` and
/// the premises about the parameter do not mix the two under one name.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn a_report_names_a_shadowed_slice_parameter_by_its_entry_value() {
    let p = gate_fixtures::project(
        "shadowed-split",
        "pub fn head(bytes: &[u8]) -> usize {\n    let (bytes, _rest) = bytes.split_at(2);\n    bytes.len()\n}\n",
    );
    let claim = "verifying \"borrow.rs\";\n\
         fn head(bytes: &[u8]) -> usize {\n    requires 2u64 <= bytes.len();\n    requires bytes.len() <= 9u64;\n    ensures true;\n} by {\n    \
         step_until(statement(1).entry);\n    have bytes.len() == old(program::bytes.len()) by close();\n    step_until(function.exit);\n}\n";
    let prepared = p.prepared().unwrap();
    let error = ProgramVerificationSession::new_program_prepared(claim, &prepared)
        .err()
        .expect("the local's length is 2; the parameter's is at least 2 but not fixed");
    let rendered = format!("{error}");
    assert!(
        rendered.contains("goal: 2u64 == old(bytes.len())")
            && rendered.contains("old(bytes.len()) <= 9u64")
            && !rendered.contains("\n  bytes.len() <= 9u64"),
        "{rendered}"
    );
}

/// A `let` that hides a scalar or reference parameter takes its name, as a
/// `let` that hides a slice parameter does: in a `have`, in a contract's
/// `at(...)`, and in a loop invariant. `old(x)` still reads the parameter.
#[test]
fn a_let_that_hides_a_parameter_takes_its_name() {
    let p = gate_fixtures::project(
        "shadowed-parameters",
        include_str!("../../design/charon-trial/gate-fixtures/shadowed-parameters/borrow.rs"),
    );
    let prepared = p.prepared().unwrap();
    let rebind = |claim: &str| {
        format!(
            "fn rebind(x: i32) -> i32 {{\n    requires x == 1;\n    ensures result == 4;\n}} by {{\n    \
             step_until(assignment(y, 1).entry);\n    have {claim} by close();\n    step_until(function.exit);\n}}\n"
        )
    };
    let contract = |claim: &str| {
        format!("fn rebind(x: i32) -> i32 {{\n    requires x == 1;\n    ensures {claim};\n}}\n")
    };
    let repoint = |claim: &str| {
        format!(
            "fn repoint(p: &mut i32, q: &mut i32) -> i32 {{\n    owns *p;\n    owns *q;\n    requires *p == 1 and *q == 2;\n    \
             ensures result == 10;\n}} by {{\n    step_until(assignment(y, 1).entry);\n    have {claim} by close();\n    step_until(function.exit);\n}}\n"
        )
    };
    let count = |invariant: &str| {
        format!(
            "fn count(n: i32) -> i32 {{\n    requires n == 2;\n    ensures result == 3;\n}} by {{\n    step_until(loop(0).entry);\n    \
             loop {{\n        invariant 0 <= i and i <= 3;\n        invariant {invariant};\n        decreases 3 - i;\n    }}\n}}\n"
        )
    };
    let or_zero =
        |claim: &str| format!("fn or_zero(x: Option<i32>) -> i32 {{ ensures {claim}; }}\n");
    let second = |claim: &str| {
        format!(
            "fn second(a: Option<i32>, b: Option<i32>) -> i32 {{\n    requires a == Option<i32>::Some(1);\n    ensures {claim};\n}}\n"
        )
    };
    // The local and the parameter it hides, each named as an expanded proof
    // names it.
    let head = |claim: &str| {
        let claim = claim
            .replace("LOCAL", "\"borrow.rs\"::head.local(0)")
            .replace("PARAMETER", "\"borrow.rs\"::head.parameter(0)");
        format!(
            "fn head(bytes: &[u8]) -> u32 {{\n    requires bytes.len() == 8u64;\n    views *bytes;\n    \
             ensures result == (bytes[1] as u32);\n}} by {{\n    step_until(assignment(val, 0).entry);\n    step();\n    \
             have {claim} by close();\n    step_until(function.exit);\n    close();\n}}\n"
        )
    };
    for (claim, holds) in [
        (rebind("x == 2"), true),
        (rebind("program::x == 2"), true),
        (rebind("old(x) == 1"), true),
        (rebind("x == 1"), false),
        (rebind("program::x == 1"), false),
        (contract("at(statement(2).entry, x) == 2"), true),
        (contract("at(statement(2).entry, x) == 1"), false),
        (contract("result == 2 * x + 2"), true),
        (repoint("*p == 9 and old(*p) == 1"), true),
        (repoint("*p == 1"), false),
        (count("n == 3"), true),
        (count("n == 2"), false),
        (
            or_zero("result == (match x { Option::Some(v) => v, Option::None => 0 })"),
            true,
        ),
        (or_zero("result == 0"), false),
        (
            second("result == (match b { Option::Some(v) => v, Option::None => 0 })"),
            true,
        ),
        (
            second("result == (match a { Option::Some(v) => v, Option::None => 0 })"),
            false,
        ),
        (head("LOCAL.len() == 4u64"), true),
        (head("LOCAL.len() == 8u64"), false),
        (head("PARAMETER.len() == 8u64"), true),
        (head("PARAMETER.len() == 4u64"), false),
        (head("val == (LOCAL[1] as u32)"), true),
        (head("val == (LOCAL[2] as u32)"), false),
        (
            head("val == (load<uint8>((LOCAL.as_ptr() as (uint8 *) + 1u64) as (uint8 *)) as u32)"),
            true,
        ),
        (head("PARAMETER.as_ptr() == LOCAL.as_ptr()"), true),
    ] {
        let sidecar = format!("verifying \"borrow.rs\";\n{claim}");
        let verified = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared);
        assert_eq!(
            verified.is_ok(),
            holds,
            "{sidecar}\n{:?}",
            verified.err().map(|error| error.to_string())
        );
    }
}
