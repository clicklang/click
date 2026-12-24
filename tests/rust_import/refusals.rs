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
    ProgramVerificationSession::new_program_prepared(claim, &sized.prepared().unwrap()).unwrap();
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
