use super::*;

/// A `bool` read owes that its byte is 0 or 1. The clause a reference grants,
/// written or derived from the signature, says so of its referent, and a
/// function that owns one proves it again on return.
#[test]
fn a_rust_bool_is_read_and_written_through_a_reference() {
    let p = Project::new(
        "pub fn read(b: &bool) -> bool { *b }
pub fn pass(b: &bool) -> bool { read(b) }
pub fn flip(b: &mut bool) -> bool { let was = *b; *b = !was; was }
pub fn again(b: &mut bool) -> bool { flip(b); *b }",
    );
    let unit = serde_json::json!({"units": {"borrow": {
        "language": "rust",
        "sources": {"borrow.rs": {}},
        "crate": {"name": "borrow", "edition": "2024", "features": [],
            "roots": ["borrow::read", "borrow::pass", "borrow::flip", "borrow::again"],
            "files": ["borrow.rs"]},
    }}});
    fs::write(p.project_file(), unit.to_string()).unwrap();
    p.refresh().unwrap();
    let sidecar = "verifying \"borrow.rs\";
fn borrow::read(b: &bool) -> bool { views *b; ensures result == *b; }
fn borrow::pass(b: &bool) -> bool { ensures result == *b; }
fn borrow::flip(b: &mut bool) -> bool { owns b[0..1]; ensures result == old(*b); }
fn borrow::again(b: &mut bool) -> bool { ensures 0 == 0; }
";
    let verify = |sidecar: &str| {
        fs::write(p.root.join("borrow.click"), sidecar).unwrap();
        ProgramVerificationSession::new_program_prepared(sidecar, p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    verify(sidecar).unwrap();
    let error = verify(&sidecar.replace("result == old(*b)", "result == *b")).unwrap_err();
    assert!(error.contains("result == *b"), "{error}");
    // A callee that promises only the byte leaves the next read unproved.
    let bytes = sidecar.replace(
        "fn borrow::flip(b: &mut bool) -> bool { owns b[0..1]; ensures result == old(*b); }",
        "extern fn borrow::flip(b: &mut bool) -> bool { owns (b as (uint8 *))[0..1]; }",
    );
    assert_ne!(bytes, sidecar);
    let error = verify(&bytes).unwrap_err();
    assert!(error.contains("whose byte may not be 0 or 1"), "{error}");
}
