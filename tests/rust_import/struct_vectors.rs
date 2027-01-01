use super::*;

const LOGS: &str = include_str!("../../design/charon-trial/struct-vectors/logs.click");

/// The copied parameter gets its field type from its recorded layout. After
/// the call, a fresh load at the same address can return the stored value,
/// while the quantified precondition still refers to the indexed read.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction and raise-lower audit"]
fn copied_generic_fields_retain_their_type_and_read_point() {
    let p = Project::with_crate_roots(
        "pub struct Packet<V> { contents: Vec<V> }
         pub fn discard<T>(x: T) { drop(x); }
         pub fn caller<V>(d: Packet<V>) { discard(d); }",
        &["borrow::caller"],
    );
    p.refresh().unwrap();
    fs::write(
        p.root.join("borrow.click"),
        r#"import click::rust::vec;
verifying "borrow.rs";
fn borrow::discard<T>(x: T) {
    consumes T(x);
    requires Destruct::ready<T>(x);
}
fn borrow::caller<V>(d: borrow::Packet<V>) {
    consumes Vec<V>(d.contents);
    requires Destruct::ready<Vec<V>>(d.contents);
} by {
    step_until(statement(0).call(borrow::discard<borrow::Packet<V>>, 0).entry);
    have statement(0).call(borrow::discard<borrow::Packet<V>>, 0).parameter(x).contents == d.contents;
    step_until(function.exit);
}
"#,
    )
    .unwrap();
    let records = check_project_round_trip(&p, "borrow.click");
    assert!(records.lines().any(|line| {
        let fields: Vec<_> = line.split('\t').collect();
        fields[4] == "step" && fields[6].contains("vec::len<V>") && fields[7].contains("at(")
    }));
}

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

/// Single-file imports have no module qualifier. The method selector in
/// the compiler's glue must still name the checked Drop implementation.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction of single-file drop glue"]
fn single_file_record_glue_calls_the_method_before_dropping_the_vector() {
    let p = Project::new(
        "pub struct Log { entries: Vec<u32> }
         impl Drop for Log { fn drop(&mut self) {} }
         pub fn wrapped(v: Vec<u32>) { let log = Log { entries: v }; }",
    );
    p.refresh().unwrap();
    let sidecar = r#"verifying "borrow.rs";
        impl Drop for Log {
            fn drop(&mut self) {
                owns *self;
                ensures self.entries == old(self.entries);
            }
        }
        impl Destruct for Log {
            fn drop_glue(&mut self) {
                owns *self;
                consumes Vec<u32>(self.entries);
            } by {
                step_until(call(Log::drop, 0).entry);
                step();
                step_until(function.exit);
            }
        }
        fn wrapped(v: Vec<u32>) { consumes Vec<u32>(v); }
    "#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &p.prepared().unwrap())
        .unwrap_or_else(|error| panic!("{}", error.report()));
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
