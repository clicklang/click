use super::*;

const LOGS: &str = include_str!("../../design/charon-trial/struct-vectors/logs.click");

/// A struct holding a vector owns it, and its drop frees it. When a plain
/// struct counted as owning nothing, each function below could return the
/// owner of a vector it had freed.
#[test]
fn a_dropped_struct_gives_up_its_vectors() {
    let p = Project::from_fixture("design/charon-trial/struct-vectors");
    fs::write(p.root.join("borrow.click"), LOGS).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(LOGS, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    for (function, before, after) in [
        ("wrapped", "consumes Vec<u32>(v);", "owns Vec<u32>(v);"),
        (
            "dropped",
            "consumes struct_vectors::Log(log);",
            "owns struct_vectors::Log(log);",
        ),
        (
            "dropped",
            "consumes struct_vectors::Log(log);",
            "owns Vec<u32>(log.entries);",
        ),
        // The generic callee drops its `T`, here the struct.
        (
            "discarded",
            "consumes Vec<u32>(log.entries);",
            "owns Vec<u32>(log.entries);",
        ),
        ("boxed", "consumes Vec<u32>(v);", "owns Vec<u32>(v);"),
        // The assignment drops the struct it replaces.
        ("replaced", "consumes Vec<u32>(a);", "owns Vec<u32>(a);"),
        ("one_arm", "consumes Vec<u32>(v);", "owns Vec<u32>(v);"),
        (
            "both",
            "consumes Vec<u32>(pair.right);",
            "owns Vec<u32>(pair.right);",
        ),
        ("optional", "consumes Vec<u32>(v);", "owns Vec<u32>(v);"),
        // An explicit `drop` frees what the end of the scope would.
        ("explicit", "consumes Vec<u32>(v);", "owns Vec<u32>(v);"),
        ("released", "consumes T(x);", "owns T(x);"),
    ] {
        let head = format!("fn struct_vectors::{function}");
        let at = LOGS.find(&head).unwrap();
        let clause = at + LOGS[at..].find(before).unwrap();
        let mut invalid = LOGS.to_string();
        invalid.replace_range(clause..clause + before.len(), after);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("a freed vector must not be returned");
        let report = error.report();
        assert!(
            report.contains("missing resource fact")
                && (report.contains("Vec<u32>") || function == "released"),
            "{function}: {after}: {report}"
        );
    }
}

/// A single-file unit names its struct without a path, which is not the
/// type parameter that `mem::drop`'s head at the struct seems to declare.
#[test]
fn a_dropped_struct_of_a_single_file_gives_up_its_vector() {
    let p = Project::new(
        "pub struct Log { entries: Vec<u32> }\npub fn wrapped(v: Vec<u32>) { let log = Log { entries: v }; }",
    );
    p.refresh().unwrap();
    let sidecar =
        "verifying \"borrow.rs\";\n\nfn wrapped(v: Vec<u32>) {\n    consumes Vec<u32>(v);\n}\n";
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    let invalid = sidecar.replace("consumes", "owns");
    let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("a freed vector must not be returned");
    assert!(
        error.report().contains("missing resource fact"),
        "{}",
        error.report()
    );
}

/// A struct's own `Drop` runs before its fields are dropped, and its
/// contract says nothing of them.
#[test]
fn a_destructor_of_a_struct_holding_an_indexed_owner_is_refused() {
    for (ty, owner) in [
        ("Vec<u32>", "Vec"),
        (
            "Option<Result<u32, std::collections::VecDeque<u32>>>",
            "VecDeque",
        ),
    ] {
        let error = Project::new(&format!(
            "pub struct Log {{ entries: {ty} }}
             impl Drop for Log {{ fn drop(&mut self) {{}} }}
             pub fn wrapped(v: {ty}) {{ let log = Log {{ entries: v }}; }}"
        ))
        .refresh()
        .unwrap_err();
        assert!(
            error.contains(&format!("destructor of a struct holding `{owner}`")),
            "{error}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust struct vector certificates"]
fn struct_vector_proofs_expand_and_replay() {
    let prepared = replay_rust_functions(
        "struct-vectors",
        LOGS,
        &["wrapped", "discarded", "replaced", "optional", "explicit"],
    );
    // A function with one pure claim is selected at that clause.
    for claim in [
        "early: bool) -> u32 {\n    consumes Vec<u32>(v);\n    ‸ensures result >= 1",
        "    ‸ensures result == old(pair.left)",
    ] {
        verify_and_replay_rust_contract(LOGS, &prepared, claim);
    }
}
