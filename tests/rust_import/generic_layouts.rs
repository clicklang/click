use super::*;

/// `Packed<u32>` has its box first: rustc puts `last` at byte 9 of 16.
const SOURCE: &str = "pub struct Packed<T> { pub first: u8, pub held: Box<T>, pub last: u8 }
pub struct Pair<T> { pub value: T, pub tag: u32 }
pub struct Outer<T> { pub inner: Box<Pair<T>>, pub count: u32 }
pub fn generic<T>(p: &mut Packed<T>) { p.last = 1; }
pub fn concrete(p: &mut Packed<u32>) { p.last = 1; }
pub fn nested(o: &mut Outer<Box<u32>>) { o.count = 1; }";

fn project() -> Project {
    let p = Project::new(SOURCE);
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2024", "features": [],
                "roots": ["borrow::generic", "borrow::concrete", "borrow::nested"],
                "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    p.refresh().unwrap();
    p
}

fn sidecar(generic: &str, concrete: &str, nested: &str) -> String {
    format!(
        "verifying \"borrow.rs\";

fn borrow::generic<T>(p: &mut borrow::Packed<T>) {{
    owns *p;
    {generic}
}}

fn borrow::concrete(p: &mut borrow::Packed<u32>) {{
    owns *p;
    {concrete}
}}

fn borrow::nested(o: &mut borrow::Outer<Box<u32>>) {{
    owns *o;
    owns *o.inner;
    {nested}
}}
"
    )
}

/// rustc may put a generic struct's fields in any order. Laying them out in
/// declaration order proved both claims about byte 16, which is past the end
/// of `Packed<u32>`.
#[test]
fn rust_generic_structs_have_the_layout_rustc_gives_them() {
    let p = project();
    let last = "ensures p.last == 1u8;";
    let at = |byte: u32| format!("ensures (p as (uint8 *))[{byte}] == 1u8;");
    let count = "ensures o.count == 1u32;";
    let verify = |sidecar: String| {
        fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
        ProgramVerificationSession::new_program_prepared(&sidecar, &p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    // `nested` names `Pair<Box<u32>>` only through a field of `Outer`.
    let inner = "ensures sizeof(borrow::Pair<Box<u32>>) == 16;";
    verify(sidecar(last, &at(9), &format!("{count}\n    {inner}"))).unwrap();
    for (generic, concrete) in [
        (at(16).as_str(), last),
        (at(9).as_str(), last),
        (last, at(16).as_str()),
        (last, at(8).as_str()),
    ] {
        let error = verify(sidecar(generic, concrete, count)).unwrap_err();
        assert!(error.contains("unclosed"), "{error}");
    }
}

/// A capture made before Click recorded field offsets says so, and is not
/// read as one whose structs have unknown layouts.
#[test]
fn a_rust_capture_without_field_offsets_asks_to_be_made_again() {
    let p = project();
    fs::write(p.root.join("borrow.click"), sidecar("", "", "")).unwrap();
    let artifact = p.artifact("borrow.rs");
    let current = fs::read(&artifact).unwrap();
    let mut old: serde_json::Value = serde_json::from_slice(&current).unwrap();
    old.as_object_mut()
        .unwrap()
        .remove("instance_offsets")
        .expect("the capture records field offsets");
    let old = serde_json::to_vec(&old).unwrap();
    fs::write(&artifact, &old).unwrap();
    let lock = fs::read_to_string(p.lock_file()).unwrap();
    let changed = lock.replace(&digest(&current), &digest(&old)).replace(
        &format!("\"bytes\": {}", current.len()),
        &format!("\"bytes\": {}", old.len()),
    );
    assert_ne!(lock, changed);
    fs::write(p.lock_file(), changed).unwrap();
    let error = p.prepared().unwrap_err();
    assert!(error.contains("has no field offsets for `"), "{error}");
    assert!(error.contains("with `click capture`"), "{error}");
}

fn digest(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    format!("{:x}", Sha256::digest(bytes))
}
