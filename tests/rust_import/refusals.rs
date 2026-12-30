use super::*;

/// An import refusal says where it is and what it refused: the source line
/// and function or struct field, the type as Rust writes it, and the callee
/// of a library call the importer has no model of.
#[test]
fn rust_import_refusals_name_their_place_and_construct() {
    for (source, expected) in [
        (
            "pub fn bad(n: u32) -> u32 {\n    let mut t = 0;\n    for i in (0..n).rev() { t = i; }\n    t\n}",
            &["borrow.rs:3 in bad:", "type `Rev<Range<u32>>`"][..],
        ),
        (
            "pub fn bad(a: u32, b: u32) -> u32 {\n    a.pow(b)\n}",
            &[
                "borrow.rs:2 in bad:",
                "unmodeled external call to `u32::pow`",
            ],
        ),
        (
            "pub struct Inner { pub a: u32 }\npub struct Outer { pub inner: Inner }\npub fn bad(o: &Outer) -> u32 { o.inner.a }",
            &[
                "borrow.rs:2 in struct `Outer`, field `inner`:",
                "nested owned field",
            ],
        ),
        // The message is built, and its index checked, when `o` is `Some` too.
        (
            "pub fn bad(o: Option<u32>, i: usize) -> u32 {\n    o.expect([\"x\", \"y\"][i])\n}",
            &["in bad:", "compact arrays require"],
        ),
    ] {
        let error = Project::new(source).refresh().unwrap_err();
        for expected in expected {
            assert!(error.contains(expected), "{expected}: {error}");
        }
    }
}

/// `Box<[u32]>` is 16 bytes, so a generic parameter that may be unsized
/// cannot be imported as one whose boxes are addresses. Before this was
/// refused, `claim` below verified with `?Sized` too, where it is false.
#[test]
fn rust_import_refuses_a_type_parameter_that_may_be_unsized() {
    let claim = "verifying \"borrow.rs\";\n\nfn borrow::set<T>(p: &mut borrow::Pair<T>) {\n    owns *p;\n    ensures (p as (uint64 *))[1] == 1u64;\n}\n";
    let import = |bound: &str, source: &str| {
        let p = Project::new(&source.replace("BOUND", bound));
        fs::write(
            p.project_file(),
            r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
                "crate": {"name": "borrow", "edition": "2024", "features": [],
                    "roots": ["borrow::set"], "files": ["borrow.rs"]}}}}"#,
        )
        .unwrap();
        fs::write(p.root.join("borrow.click"), claim).unwrap();
        p.refresh().map(|()| p)
    };
    let pair = "#[repr(C)]\npub struct Pair<TBOUND> { pub first: Box<T>, pub second: u64 }\npub fn set<TBOUND>(p: &mut Pair<T>) { p.second = 1; }";
    let sized = import("", pair).unwrap();
    ProgramVerificationSession::new_program_prepared(claim, sized.prepared().unwrap()).unwrap();
    for source in [
        pair,
        "pub fn set<TBOUND>(p: &mut Option<Box<T>>, q: &mut Option<Box<T>>) { std::mem::swap(p, q); }",
        "pub fn set<TBOUND>(p: &T) -> &T { p }",
    ] {
        let error = import(": ?Sized", source)
            .err()
            .expect("an unsized parameter");
        assert!(error.contains("may be unsized (`?Sized`)"), "{error}");
    }
}

/// Dropping an unread `Result` tests its variant to choose what to free. With
/// a payload in both variants that test ended in an internal error; an
/// `Option`'s was always refused as a condition the facts do not decide.
#[test]
fn an_undecided_result_drop_is_refused_as_an_undecided_condition() {
    let p = Project::new("pub fn popped(q: &mut Vec<Result<Box<u32>, u32>>) { q.pop(); }");
    let unit = serde_json::json!({"units": {"borrow": {
        "language": "rust",
        "sources": {"borrow.rs": {}},
        "crate": {"name": "borrow", "edition": "2024", "features": [],
            "roots": ["borrow::popped"], "files": ["borrow.rs"]},
    }}});
    fs::write(p.project_file(), unit.to_string()).unwrap();
    p.refresh().unwrap();
    let sidecar = "import click::rust::vec;
verifying \"borrow.rs\";

fn borrow::popped(q: &mut Vec<Result<Box<u32>, u32>>) { }
";
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let error = ProgramVerificationSession::new_program_prepared(sidecar, p.prepared().unwrap())
        .map(|_| ())
        .expect_err("the omitted proof does not split on the popped value");
    let report = error.report();
    assert!(
        report.contains("is Ok` is one exact truth value; got 2 feasible condition paths")
            && !report.contains("execution identity"),
        "{report}"
    );
}
