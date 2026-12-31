use super::*;

/// `Packed<u32>` has its box first: rustc puts `last` at byte 9 of 16.
const SOURCE: &str = "pub struct Packed<T> { pub first: u8, pub held: Box<T>, pub last: u8 }
pub struct Pair<T> { pub value: T, pub tag: u32 }
pub struct Outer<T> { pub inner: Box<Pair<T>>, pub count: u32 }
pub fn generic<T>(p: &mut Packed<T>) { p.last = 1; }
pub fn concrete(p: &mut Packed<u32>) { p.last = 1; }
pub fn nested(o: &mut Outer<Box<u32>>) { o.count = 1; }";

pub(super) fn project(source: &str, roots: &[String]) -> Project {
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
        ProgramVerificationSession::new_program_prepared(&sidecar, p.prepared().unwrap())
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

/// A view of a value whose size is known only as `sizeof(T)` lets a later
/// clause of the contract read it, as it does at any other type.
#[test]
fn a_rust_contract_reads_a_viewed_generic_value() {
    let p = project(
        "pub fn look<T>(x: &T) {}\npub fn peek<T>(x: &Option<T>) {}",
        &["look", "peek"].map(|root| format!("borrow::{root}")),
    );
    let sidecar = "verifying \"borrow.rs\";
resource seen<T>(v: T) { }
resource held<T>(v: Option<T>) { }
fn borrow::look<T>(x: &T) { views *x; views seen<T>(*x); }
fn borrow::peek<T>(x: &Option<T>) { views *x; views held<T>(*x); }
";
    let verify = |sidecar: &str| {
        fs::write(p.root.join("borrow.click"), sidecar).unwrap();
        ProgramVerificationSession::new_program_prepared(sidecar, p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    verify(sidecar).unwrap();
    // Without the view there is no authority to read it.
    let error = verify(&sidecar.replace("(x: &T) { views *x;", "(x: &T) {")).unwrap_err();
    assert!(
        error.contains("required access authority is unavailable"),
        "{error}"
    );
}

/// A parameter whose size is unknown can be borrowed, and a write to it may
/// reach every byte after its first: `Option<u64>` has 16. Taking it for eight
/// bytes proved that the write keeps the ninth.
#[test]
fn a_borrowed_rust_parameter_of_unknown_size_is_written_whole() {
    let p = project(
        "pub fn put<T: Copy>(mut x: Option<T>, y: Option<T>, n: &mut u32) {
    let p = &mut x;
    *p = y;
    *n = 2;
}",
        &["borrow::put".to_string()],
    );
    let verify = |claim: &str| {
        let sidecar = format!(
            "verifying \"borrow.rs\";
fn borrow::put<T>(x: Option<T>, y: Option<T>, n: &mut u32) {{
    ensures *n == 2u32;
}} by {{
    step_until(statement(1).entry);
    let before = statement(1).entry;
    step_until(statement(2).entry);
    have {claim} by {{ close(); }}
    step_until(function.exit);
    close();
}}
"
        );
        fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
        ProgramVerificationSession::new_program_prepared(&sidecar, p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    verify("*p == y").unwrap();
    let kept = "(p as (uint8 *))[8] == at(before, (p as (uint8 *))[8])";
    let error = verify(kept).unwrap_err();
    assert!(error.contains("may have written it"), "{error}");
}

/// A borrowed value has the bytes of its type and no more. A block of eight
/// bytes let a proof view byte 2 of a two-byte value.
#[test]
fn a_borrowed_rust_value_of_unknown_size_has_no_assumed_bytes() {
    let p = project(
        "pub fn parameter<T: Copy>(mut a: Option<T>, y: Option<T>) {
    let p = &mut a;
    *p = y;
}
pub fn local<T: Copy>(w: Option<T>, y: Option<T>) {
    let mut a = w;
    let p = &mut a;
    *p = y;
}
pub fn known(mut a: Option<u8>, y: Option<u8>) {
    let p = &mut a;
    *p = y;
}
pub fn put<T: Copy>(p: &mut Option<T>, y: Option<T>) { *p = y; }
pub fn look<T: Copy>(p: &Option<T>) {}
pub fn lend<T: Copy>(mut a: Option<T>, y: Option<T>) { put(&mut a, y); look(&a); }",
        &["parameter", "local", "known", "put", "look", "lend"]
            .map(|name| format!("borrow::{name}")),
    );
    let verify = |signature: &str, size: &str, entry: u32, claim: &str| {
        let sidecar = format!(
            "verifying \"borrow.rs\";
fn borrow::{signature} {{ {size} ensures 0 == 0; }} by {{
    step_until(statement({entry}).entry);
    have {claim} by {{ close(); }}
    step_until(function.exit);
    close();
}}
"
        );
        fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
        ProgramVerificationSession::new_program_prepared(&sidecar, p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    // The value is written whole, so a callee can take it as initialized.
    let lend = "verifying \"borrow.rs\";
fn borrow::put<T>(p: &mut Option<T>, y: Option<T>) { owns *p; ensures *p == y; }
fn borrow::look<T>(p: &Option<T>) { views *p; ensures 0 == 0; }
fn borrow::lend<T>(a: Option<T>, y: Option<T>) { ensures 0 == 0; }
";
    ProgramVerificationSession::new_program_prepared(lend, p.prepared().unwrap()).unwrap();
    let two = "requires sizeof(Option<T>) == 2;";
    let past = "viewable((p as (uint8 *))[2..3])";
    for (signature, old, entry) in [
        ("parameter<T>(a: Option<T>, y: Option<T>)", "a", 1),
        ("local<T>(w: Option<T>, y: Option<T>)", "w", 2),
    ] {
        verify(signature, "", entry, &format!("*p == {old}")).unwrap();
        for size in ["", two] {
            let error = verify(signature, size, entry, past).unwrap_err();
            assert!(error.contains(past), "{signature} {size}: {error}");
        }
    }
    let known = "known(a: Option<u8>, y: Option<u8>)";
    verify(known, "", 1, "viewable((p as (uint8 *))[0..2])").unwrap();
    let error = verify(known, "", 1, past).unwrap_err();
    assert!(error.contains(past), "{error}");
}

/// A callee can take the tail of a whole value of unknown size, up to its
/// size or to an equal length, but not as written: a `None` leaves bytes 8 to
/// 15 of an `Option<u64>` as they were.
#[test]
fn a_whole_rust_value_of_unknown_size_lends_its_tail() {
    let p = project(
        "pub fn touch<T: Copy>(p: &mut Option<T>) {}
pub fn look<T: Copy>(p: &mut Option<T>, m: u64) {}
pub fn lend<T: Copy>(mut a: Option<T>, m: u64) { touch(&mut a); look(&mut a, m); }",
        &["touch", "look", "lend"].map(|name| format!("borrow::{name}")),
    );
    let prepared = p.prepared().unwrap();
    let verify = |size: &str, touch: &str, look: &str| {
        let sidecar = format!(
            "verifying \"borrow.rs\";
fn borrow::touch<T>(p: &mut Option<T>) {{ requires sizeof(Option<T>) {size}; {touch} }}
fn borrow::look<T>(p: &mut Option<T>, m: u64) {{
    requires sizeof(Option<T>) {size};
    requires m == sizeof(Option<T>);
    {look};
}}
fn borrow::lend<T>(a: Option<T>, m: u64) {{
    requires sizeof(Option<T>) {size};
    requires m == sizeof(Option<T>);
    ensures 0 == 0;
}}
"
        );
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    let byte = "(p as (uint8 *))[15..16]";
    let unwritten = format!("consumes {byte}; produces uninitialized({byte});");
    for end in ["sizeof(Option<T>)", "m"] {
        for size in ["== 16", ">= 16"] {
            let tail = format!("(p as (uint8 *))[8..{end}]");
            let raw = format!("owns uninitialized({tail})");
            let written = format!("views {tail}");
            verify(size, "owns *p;", &raw).unwrap();
            for touch in ["owns *p;", &unwritten] {
                let error = verify(size, touch, &written).unwrap_err();
                assert!(
                    error.contains("has not initialized every byte"),
                    "{size} {touch} {end}: {error}"
                );
            }
        }
    }
}

/// A store through a pointer fills the whole value of unknown size that a
/// clause left unwritten, and so does a call that hands a local back written.
/// A store on one path, a store elsewhere, and bytes taken later do not.
#[test]
fn a_whole_store_fills_an_unwritten_rust_value_of_unknown_size() {
    let source = "pub fn put<T: Copy>(p: &mut Option<T>, y: Option<T>) { *p = y; }
pub fn plain<T: Copy>(p: &mut T, y: T) { *p = y; }
pub fn both<T: Copy>(p: &mut Option<T>, y: Option<T>, b: bool) { if b { *p = y; } else { *p = None; } }
pub fn one<T: Copy>(p: &mut Option<T>, y: Option<T>, b: bool) { if b { *p = y; } }
pub fn other<T: Copy>(p: &mut Option<T>, q: &mut Option<T>, y: Option<T>) { *q = y; }
pub fn take<T: Copy>(p: &mut Option<T>) {}
pub fn taken<T: Copy>(p: &mut Option<T>, y: Option<T>) { *p = y; take(p); }
pub fn again<T: Copy>(p: &mut Option<T>, y: Option<T>) { *p = y; take(p); *p = y; }
pub fn look<T: Copy>(p: &Option<T>) {}
pub fn refilled<T: Copy>(mut a: Option<T>, y: Option<T>) { take(&mut a); put(&mut a, y); look(&a); }
pub fn emptied<T: Copy>(mut a: Option<T>, y: Option<T>) { put(&mut a, y); take(&mut a); look(&a); }";
    let names = [
        "put", "plain", "both", "one", "other", "take", "taken", "again", "look", "refilled",
        "emptied",
    ];
    let p = project(source, &names.map(|root| format!("borrow::{root}")));
    let prepared = p.prepared().unwrap();
    let fills = "consumes uninitialized(*p); produces *p;";
    let option = "p: &mut Option<T>, y: Option<T>";
    let verify = |contract: &str, taking: &str| {
        let sidecar = format!(
            "verifying \"borrow.rs\";

fn borrow::take<T>(p: &mut Option<T>) {{ {taking} }}
fn borrow::look<T>(p: &Option<T>) {{ views *p; ensures 0 == 0; }}
fn borrow::put<T>({option}) {{ {fills} }}
{contract}
"
        );
        let line = sidecar[..sidecar.find(contract).unwrap()].lines().count() + 1;
        let column = contract.find(" { ").unwrap() + 4;
        fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
        click::surface::verify_sources_at(
            &sidecar,
            &click::surface::ProgramInputs::program(&prepared),
            line,
            column,
        )
        .map(|_| ())
        .map_err(|error| format!("{error:?} {error}"))
    };
    let whole = "consumes *p; produces uninitialized(*p);";
    let bytes = "consumes (p as (uint8 *))[0..sizeof(Option<T>)];
        produces uninitialized((p as (uint8 *))[0..sizeof(Option<T>)]);";
    for contract in [
        format!("fn borrow::plain<T>(p: &mut T, y: T) {{ {fills} }}"),
        format!("fn borrow::both<T>({option}, b: bool) {{ {fills} }}"),
        format!("fn borrow::again<T>({option}) {{ {fills} }}"),
        "fn borrow::refilled<T>(a: Option<T>, y: Option<T>) { ensures 0 == 0; }".to_string(),
    ] {
        verify(&contract, whole).unwrap_or_else(|error| panic!("{contract}: {error}"));
    }
    for (contract, taking) in [
        (
            format!("fn borrow::one<T>({option}, b: bool) {{ {fills} }}"),
            whole,
        ),
        (
            format!(
                "fn borrow::other<T>(p: &mut Option<T>, q: &mut Option<T>, y: Option<T>) {{ {fills} owns *q; }}"
            ),
            whole,
        ),
        (
            format!("fn borrow::taken<T>({option}) {{ {fills} }}"),
            whole,
        ),
        (
            format!("fn borrow::taken<T>({option}) {{ {fills} }}"),
            bytes,
        ),
        (
            "fn borrow::emptied<T>(a: Option<T>, y: Option<T>) { ensures 0 == 0; }".to_string(),
            whole,
        ),
    ] {
        let error = verify(&contract, taking).unwrap_err();
        assert!(
            error.contains("unwritten") || error.contains("initialized"),
            "{contract}: {error}"
        );
    }
}

/// Assigning to a local that is borrowed writes the memory the borrow reads.
/// Each `ensures` holds. A claim that names the replaced value instead is
/// refused, checked for one form of each kind: a plain read, a join and a move.
#[test]
fn a_borrow_after_a_rust_assignment_reads_the_new_value() {
    let o = "Option<u32>";
    let source = format!(
        "pub fn borrowed(mut a: {o}, y: {o}) -> {o} {{ a = y; let q = &a; *q }}
pub fn written(mut a: {o}, x: {o}, y: {o}) -> {o} {{ let p = &mut a; *p = x; a = y; let q = &a; *q }}
pub fn lent(mut a: {o}, y: {o}) -> {o} {{ let r = read(&a); a = y; read(&a) }}
pub fn one_arm(mut a: {o}, y: {o}, c: bool) -> {o} {{ if c {{ a = y; }} let q = &a; *q }}
pub fn called(mut a: {o}, y: {o}) -> {o} {{ a = read(&y); read(&a) }}
pub fn cleared(mut a: {o}, y: {o}) -> {o} {{ a = None; let q = &a; *q }}
pub fn taken(mut a: {o}, y: {o}) -> {o} {{ a = y; a.take() }}
pub fn matched(mut a: {o}, y: {o}) -> u32 {{ a = y; let q = &a; match *q {{ Some(v) => v, None => 0 }} }}
pub fn moved(mut a: Vec<u32>, y: Vec<u32>) -> usize {{ let b = a; a = y; let q = &a; q.len() }}
pub fn generic<T: Copy>(mut a: Option<T>, y: Option<T>) -> u32 {{ take(&mut a); a = y; look(&a) }}
pub fn read(p: &{o}) -> {o} {{ *p }}
pub fn take<T: Copy>(p: &mut Option<T>) {{}}
pub fn look<T: Copy>(p: &Option<T>) -> u32 {{ 7 }}"
    );
    let sidecar = format!(
        "verifying \"borrow.rs\";
fn borrow::read(p: &{o}) -> {o} {{ views *p; ensures result == *p; }}
fn borrow::take<T>(p: &mut Option<T>) {{ consumes *p; produces uninitialized(*p); }}
fn borrow::look<T>(p: &Option<T>) -> u32 {{ views *p; ensures result == 7u32; }}
fn borrow::borrowed(a: {o}, y: {o}) -> {o} {{ ensures result == y; }}
fn borrow::written(a: {o}, x: {o}, y: {o}) -> {o} {{ ensures result == y; }}
fn borrow::lent(a: {o}, y: {o}) -> {o} {{ ensures result == y; }}
fn borrow::one_arm(a: {o}, y: {o}, c: bool) -> {o} {{ ensures c implies result == y; }}
fn borrow::called(a: {o}, y: {o}) -> {o} {{ ensures result == y; }}
fn borrow::cleared(a: {o}, y: {o}) -> {o} {{ ensures result == {o}::None; }}
fn borrow::taken(a: {o}, y: {o}) -> {o} {{ ensures result == y; }}
fn borrow::matched(a: {o}, y: {o}) -> u32 {{ ensures y == {o}::None implies result == 0u32; }}
fn borrow::moved(a: Vec<u32>, y: Vec<u32>) -> usize {{ ensures result == old(y.len()); }}
fn borrow::generic<T>(a: Option<T>, y: Option<T>) -> u32 {{ ensures result == 7u32; }}
"
    );
    let roots = [
        "borrowed", "written", "lent", "one_arm", "called", "cleared", "taken", "matched", "moved",
        "generic", "read", "take", "look",
    ];
    let p = project(&source, &roots.map(|root| format!("borrow::{root}")));
    let check = |sidecar: &str| {
        fs::write(p.root.join("borrow.click"), sidecar).unwrap();
        verified(&p)
    };
    check(&sidecar).unwrap();
    let callees = sidecar.find("fn borrow::borrowed(").unwrap();
    for (function, claim, replaced) in [
        ("written", "result == y;", "result == x;"),
        ("one_arm", "result == y;", "result == a;"),
        ("moved", "old(y.len());", "old(a.len());"),
    ] {
        let start = format!("fn borrow::{function}(");
        let contract = sidecar
            .lines()
            .find(|line| line.starts_with(&start))
            .unwrap();
        assert!(contract.contains(claim));
        let false_claim = contract.replace(claim, replaced);
        let error = check(&format!("{}{false_claim}\n", &sidecar[..callees])).unwrap_err();
        assert!(error.contains("unclosed goal"), "{function}: {error}");
    }
}

/// A vector is three words with the standard allocator alone: this one also
/// holds its allocator's address, and takes 32 bytes. The claim starts after
/// `v`'s old vector is dropped: that call may write whatever the vector held.
#[test]
fn a_rust_vector_with_another_allocator_has_no_assumed_size() {
    let source = |allocator: &str| {
        format!(
            "#![feature(allocator_api)]
pub fn put<T>(v: &mut Vec<T, {allocator}>, w: Vec<T, {allocator}>) {{ *v = w; }}"
        )
    };
    let sidecar = "verifying \"borrow.rs\";
fn borrow::put<T>(v: &mut Vec<T>, w: Vec<T>) {
    requires Destruct::ready<Vec<T>>(*v);
} by {
    step_until(function.exit);
    have (v as (uint8 *))[24]
        == at(statement(0).region(5).effect, (v as (uint8 *))[24]) by { close(); }
    close();
}
";
    let verify = |allocator: &str| {
        let p = project(&source(allocator), &["borrow::put".to_string()]);
        fs::write(p.root.join("borrow.click"), sidecar).unwrap();
        ProgramVerificationSession::new_program_prepared(sidecar, p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    verify("std::alloc::Global").unwrap();
    let error = verify("&'static std::alloc::System").unwrap_err();
    assert!(error.contains("may have written it"), "{error}");
}

/// A call given a vector may change what the vector holds, never the slice the
/// caller holds beside it.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verifies a Charon import"]
fn charon_a_slice_keeps_its_values_across_calls_given_a_vector() {
    let p = project(
        "pub fn id(x: u32) -> u32 { x }
pub fn put(v: &mut Vec<u32>, x: u32) { v.push(x); }
pub fn dropped(v: Vec<u32>, d: &[u32], i: usize) -> u32 { drop(v); d[i] }
pub fn stored(d: &mut [u32], v: &mut Vec<u32>, i: usize) -> u32 { d[i] = 3; put(v, 1); d[i] }
pub fn looped(d: &[u32], v: Vec<u32>, n: usize) -> u32 {
    let mut i = 0;
    let mut t = 0;
    while i < n { t = id(d[i]); i = i + 1; }
    t
}",
        &["id", "put", "dropped", "stored", "looped"].map(|name| format!("borrow::{name}")),
    );
    let sidecar = "import click::rust::vec;
verifying \"borrow.rs\";
fn borrow::id(x: u32) -> u32 { ensures result == x; }
fn borrow::put(v: &mut Vec<u32>, x: u32) {
    requires v.len() < 1000u64;
    ensures v.len() == old(v.len()) + 1;
}
fn borrow::dropped(v: Vec<u32>, d: &[u32], i: usize) -> u32 {
    requires i < d.len();
    ensures result == d[i];
}
fn borrow::stored(d: &mut [u32], v: &mut Vec<u32>, i: usize) -> u32 {
    requires v.len() < 1000u64;
    requires i < d.len();
    ensures result == 3u32;
}
fn borrow::looped(d: &[u32], v: Vec<u32>, n: usize) -> u32 {
    requires n <= d.len();
} by {
    step_until(loop(0).entry);
    loop { decreases n - i; invariant i <= n; }
    step_until(function.exit);
    close();
}
";
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, p.prepared().unwrap())
        .unwrap_or_else(|error| panic!("{error:?}"));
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

/// Whether `borrow.click` of `p` verifies with the sidecars it imports.
fn verified(p: &Project) -> Result<(), String> {
    let path = p.root.join("borrow.click");
    let entry = fs::read_to_string(&path).unwrap();
    let project = click::cli::read_click_project(&path, &entry)?;
    let inputs = click::cli::read_verification_inputs_for_project(&path, &entry, &project)?;
    click::surface::verify_project_with_summary(&project, &inputs.program_inputs())
        .and_then(|(_, result)| result)
        .map(|_| ())
        .map_err(|error| error.report())
}

/// `#[repr(u32)]` makes `K` eight bytes, with its payload at byte 4, and
/// leaves its declaration the same. A contract proved for the two-byte `K`
/// says that a store of one keeps byte 4.
#[test]
fn a_rust_contract_is_not_imported_for_an_enum_of_another_size() {
    let source = "pub enum K { A(u8), B }
pub fn put(p: &mut TYPE, q: TYPE) { *p = q; }
pub fn via(p: &mut TYPE, q: TYPE) { put(p, q); }
";
    let keeps = |byte: u32| {
        format!("owns *p; ensures (p as (uint8 *))[{byte}] == old((p as (uint8 *))[{byte}]);")
    };
    // The largest leaves a size the kernel keeps symbolic.
    for (ty, byte, attribute, same) in [
        ("K", 4, "", true),
        ("K", 4, "#[repr(u32)] ", false),
        ("K", 4, "#[repr(align(8192))] ", false),
        ("Option<K>", 8, "", true),
        ("Option<K>", 8, "#[repr(u32)] ", false),
        ("Option<Option<K>>", 8, "#[repr(u32)] ", false),
    ] {
        let source = source.replace("TYPE", ty);
        let p = Project::isolated(&format!("{attribute}{source}"));
        fs::write(p.root.join("one.rs"), &source).unwrap();
        fs::write(
            p.project_file(),
            r#"{"units": {
                "one": {"language": "rust", "sources": {"one.rs": {}}},
                "borrow": {"language": "rust", "sources": {"borrow.rs": {}}}}}"#,
        )
        .unwrap();
        p.refresh().unwrap();
        let claim = keeps(byte);
        fs::write(
            p.root.join("one.click"),
            format!("verifying \"one.rs\";\nfn put(p: &mut {ty}, q: {ty}) {{ {claim} }}\n"),
        )
        .unwrap();
        fs::write(
            p.root.join("borrow.click"),
            format!(
                "import \"one.click\";\nverifying \"borrow.rs\";\nfn via(p: &mut {ty}, q: {ty}) {{ {claim} }}\n"
            ),
        )
        .unwrap();
        let result = verified(&p);
        assert_eq!(result.is_ok(), same, "{ty} {attribute}: {result:?}");
        if let Err(error) = result {
            let differs = "the two sidecars' sources declare `K` differently";
            assert!(error.contains(differs), "{ty} {attribute}: {error}");
        }
    }
}

/// rustc puts `last` at byte 5 of `Trio<u32>`, and at byte 4 when the source
/// has it before `first`. A contract proved for one is not one of the other,
/// also where only a box in another struct names it.
#[test]
fn a_rust_contract_is_not_imported_for_a_struct_of_another_layout() {
    let trio = "pub struct Trio<T> { pub first: u8, pub last: u8, pub value: T }";
    let moved = "pub struct Trio<T> { pub last: u8, pub first: u8, pub value: T }";
    let in_order = "#[repr(C)] pub struct Trio<T> { pub first: u8, pub last: u8, pub value: T }";
    for (other, field, byte, same) in [
        (trio, "trio", 4, true),
        (moved, "trio", 4, false),
        (in_order, "trio", 4, false),
        (trio, "outer", 0, true),
        (moved, "outer", 0, false),
    ] {
        let (ty, last) = match field {
            "trio" => ("Trio<u32>", "last"),
            _ => ("Outer<u32>", "count"),
        };
        let source = |declared: &str| {
            format!(
                "{declared}
pub struct Outer<T> {{ pub inner: Box<Trio<T>>, pub count: u8 }}
pub fn put(p: &mut {ty}) {{ p.{last} = 1; }}
pub fn via(p: &mut {ty}) {{ put(p); }}
"
            )
        };
        let p = Project::isolated(&source(other));
        fs::write(p.root.join("one.rs"), source(trio)).unwrap();
        let unit = |file: &str| {
            serde_json::json!({"language": "rust", "sources": {file: {}},
                "crate": {"name": "k", "edition": "2024", "features": [],
                    "roots": ["k::put", "k::via"], "files": [file]}})
        };
        let units = serde_json::json!({"units": {
            "one": unit("one.rs"), "borrow": unit("borrow.rs")}});
        fs::write(p.project_file(), units.to_string()).unwrap();
        p.refresh().unwrap();
        let claim =
            format!("owns *p; ensures (p as (uint8 *))[{byte}] == old((p as (uint8 *))[{byte}]);");
        fs::write(
            p.root.join("one.click"),
            format!("verifying \"one.rs\";\nfn k::put(p: &mut k::{ty}) {{ {claim} }}\n"),
        )
        .unwrap();
        fs::write(
            p.root.join("borrow.click"),
            format!(
                "import \"one.click\";\nverifying \"borrow.rs\";\nfn k::via(p: &mut k::{ty}) {{ {claim} }}\n"
            ),
        )
        .unwrap();
        let result = verified(&p);
        assert_eq!(result.is_ok(), same, "{field} of {other}: {result:?}");
        if let Err(error) = result {
            let differs = "the two sidecars' sources declare `k::Trio<u32>` differently";
            assert!(error.contains(differs), "{field} of {other}: {error}");
        }
    }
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
