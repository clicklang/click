use super::*;

/// `Packed<u32>` has its box first: rustc puts `last` at byte 9 of 16.
const SOURCE: &str = "pub struct Packed<T> { pub first: u8, pub held: Box<T>, pub last: u8 }
pub struct Pair<T> { pub value: T, pub tag: u32 }
pub struct Outer<T> { pub inner: Box<Pair<T>>, pub count: u32 }
pub fn generic<T>(p: &mut Packed<T>) { p.last = 1; }
pub fn concrete(p: &mut Packed<u32>) { p.last = 1; }
pub fn nested(o: &mut Outer<Box<u32>>) { o.count = 1; }";

fn project(source: &str, roots: &[String]) -> Project {
    let p = Project::new(source);
    let unit = serde_json::json!({"units": {"borrow": {
        "language": "rust",
        "sources": {"borrow.rs": {}},
        "crate": {"name": "borrow", "edition": "2024", "features": [],
            "roots": roots, "files": ["borrow.rs"]},
    }}});
    fs::write(p.project_file(), unit.to_string()).unwrap();
    p.refresh().unwrap();
    p
}

fn layouts_project() -> Project {
    project(
        SOURCE,
        &["generic", "concrete", "nested"].map(|root| format!("borrow::{root}")),
    )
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
    let p = layouts_project();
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
    // `Packed` holds a box of `T`, so its layout is the same at every `T`.
    verify(sidecar(&at(9), &at(9), &format!("{count}\n    {inner}"))).unwrap();
    for (generic, concrete) in [
        (at(16).as_str(), last),
        (at(8).as_str(), last),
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
    let p = layouts_project();
    fs::write(p.root.join("borrow.click"), sidecar("", "", "")).unwrap();
    let artifact = p.artifact("borrow.rs");
    let current = fs::read(&artifact).unwrap();
    // The text, since the translation's shared values depend on key order.
    let text = String::from_utf8(current.clone()).unwrap();
    let start = text
        .find("\"instance_offsets\":")
        .expect("recorded offsets");
    let end = start + text[start..].find("},").unwrap() + "},".len();
    let old = format!("{}{}", &text[..start], &text[end..]).into_bytes();
    fs::write(&artifact, &old).unwrap();
    let lock = fs::read_to_string(p.lock_file()).unwrap();
    let changed = lock.replace(&digest(&current), &digest(&old)).replace(
        &format!("\"bytes\": {}", current.len()),
        &format!("\"bytes\": {}", old.len()),
    );
    assert_ne!(lock, changed);
    fs::write(p.lock_file(), changed).unwrap();
    let error = p.prepared().unwrap_err();
    assert!(
        error.contains("has no field offsets for `borrow::"),
        "{error}"
    );
    assert!(error.contains("with `click capture`"), "{error}");
}

/// Finding an instance's layout costs the length of the type that names it,
/// however many other instances the capture records.
#[test]
fn rust_instance_layouts_are_found_without_scanning_the_capture() {
    let work = |uses: usize, unrelated: usize| {
        let mut source = String::from("pub struct Pair<T> { pub value: T, pub tag: u32 }\n");
        let mut roots = Vec::new();
        for index in 0..uses {
            source += &format!("pub fn f{index}(p: &mut Pair<u64>) {{ p.tag = 1; }}\n");
            roots.push(format!("borrow::f{index}"));
        }
        for index in 0..unrelated {
            source += &format!(
                "pub struct S{index}<T> {{ pub value: T }}\npub fn g{index}(p: &mut S{index}<u64>) {{ p.value = 1; }}\n"
            );
            roots.push(format!("borrow::g{index}"));
        }
        let p = project(&source, &roots);
        click::instrumentation::measure_deterministic_work(|| p.prepared().unwrap()).1
    };
    let per_use = |unrelated| work(16, unrelated) - work(8, unrelated);
    let baseline = per_use(0);
    assert!(baseline > 0);
    for unrelated in [8, 32] {
        assert_eq!(
            per_use(unrelated),
            baseline,
            "{unrelated} unrelated instances"
        );
    }
    assert_eq!(work(32, 0) - work(16, 0), 2 * baseline);
}

fn digest(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    format!("{:x}", Sha256::digest(bytes))
}
