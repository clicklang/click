use super::*;

const SOURCE: &str = "pub struct Padded { pub a: u32, pub b: u8 }
pub struct Held { pub value: Option<u32>, pub count: u32 }
pub fn bytes(p: &mut Option<u32>) { }
pub fn typed(p: &mut Option<u32>) { *p = None; }
pub fn padded_bytes(p: &mut Padded) { }
pub fn generic<T>(p: &mut T) { }
pub fn lends_none(p: &mut Option<u32>) { *p = None; bytes(p); }
pub fn lends_local() -> u32 { let mut o: Option<u32> = None; bytes(&mut o); 0 }
pub fn lends_field() -> u32 { let mut h = Held { value: None, count: 1 }; bytes(&mut h.value); h.count }
pub fn lends_input(mut h: Held) -> u32 { bytes(&mut h.value); 0 }
pub fn lends_generic(p: &mut Padded) { generic(p); padded_bytes(p); }
pub fn writes(p: &mut Option<u32>) { *p = None; }
pub fn keeps(h: &mut Held) { typed(&mut h.value); h.count = 1; typed(&mut h.value); }
pub fn tag(p: &mut Option<bool>) { }
";

/// Each name with its signature and what its contract holds beside the claim
/// under test.
const HELPERS: &str = "verifying \"borrow.rs\";
fn borrow::bytes(p: &mut Option<u32>) { views (p as (uint8 *))[0..8]; ensures defined((p as (uint8 *))[5]); }
fn borrow::typed(p: &mut Option<u32>) { owns *p; ensures *p == Option<uint32>::None; }
fn borrow::padded_bytes(p: &mut borrow::Padded) { owns (p as (uint8 *))[0..8]; ensures defined((p as (uint8 *))[6]); }
";

/// rustc leaves bytes 4 to 7 of a `None` in an `Option<u32>`, and bytes 5 to 7
/// of a `Padded`, as they were. A clause at the value's own type says nothing
/// of them, whichever way the value came to be there.
#[test]
fn the_bytes_of_an_enum_or_a_type_parameter_are_not_written_by_its_value() {
    let roots = [
        "bytes",
        "typed",
        "padded_bytes",
        "generic",
        "lends_none",
        "lends_local",
        "lends_field",
        "lends_input",
        "lends_generic",
        "writes",
        "keeps",
        "tag",
    ]
    .map(|root| format!("borrow::{root}"));
    let p = generic_layouts::project(SOURCE, &roots);
    let prepared = p.prepared().unwrap();
    let check = |helpers: &str, function: &str| {
        let sidecar = format!("{HELPERS}{helpers}\n{function}\n");
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).map(|_| ())
    };
    let generic = "fn borrow::generic<T>(p: &mut T) { owns *p; ensures 0 == 0; }";
    let none = "fn borrow::lends_none(p: &mut Option<u32>) { owns *p; ensures defined((p as (uint8 *))[5]); }";
    for (helpers, function) in [
        ("", none),
        ("", "fn borrow::lends_local() -> u32 { ensures 0 == 0; }"),
        ("", "fn borrow::lends_field() -> u32 { ensures 0 == 0; }"),
        (
            "",
            "fn borrow::lends_input(h: borrow::Held) -> u32 { ensures 0 == 0; }",
        ),
        // A generic function does not turn its value into written bytes.
        (
            "",
            "fn borrow::generic<T>(p: &mut T) { consumes *p; produces (p as (uint8 *))[0u64..sizeof(T)]; ensures 0 == 0; }",
        ),
        (
            generic,
            "fn borrow::lends_generic(p: &mut borrow::Padded) { owns *p; ensures defined((p as (uint8 *))[6]); }",
        ),
        (
            "",
            "fn borrow::writes(p: &mut Option<u32>) { consumes *p; produces (p as (uint8 *))[0..8]; ensures 0 == 0; }",
        ),
        // The store writes a value where there was none, not its bytes.
        (
            "",
            "fn borrow::writes(p: &mut Option<u32>) { consumes uninitialized(*p); produces (p as (uint8 *))[0..8]; ensures 0 == 0; }",
        ),
        (
            "",
            "fn borrow::keeps(h: &mut borrow::Held) { consumes *h; produces (h as (uint8 *))[0..12]; ensures 0 == 0; }",
        ),
    ] {
        let error = check(helpers, function)
            .err()
            .unwrap_or_else(|| panic!("a false claim must fail: {function}"));
        let rendered = format!("{error:?} {error}");
        assert!(
            rendered.contains("not initialized every byte"),
            "{function}: {rendered}"
        );
    }
    for (helpers, function) in [
        (
            "",
            "fn borrow::writes(p: &mut Option<u32>) { consumes uninitialized(*p); produces *p; ensures *p == Option<uint32>::None; }",
        ),
        (
            "",
            "fn borrow::writes(p: &mut Option<u32>) { consumes *p; produces uninitialized((p as (uint8 *))[0..8]); ensures 0 == 0; }",
        ),
        // The value lent at its own type, and the bytes of the field beside it.
        (
            "",
            "fn borrow::keeps(h: &mut borrow::Held) { owns *h; ensures h.count == 1u32; }",
        ),
        (
            "",
            "fn borrow::keeps(h: &mut borrow::Held) { consumes *h; produces h.value; produces (&h.count as (uint8 *))[0..4]; ensures 0 == 0; }",
        ),
        ("", generic),
        // One byte holds the whole value.
        (
            "",
            "fn borrow::tag(p: &mut Option<bool>) { consumes *p; produces (p as (uint8 *))[0..1]; ensures 0 == 0; }",
        ),
    ] {
        check(helpers, function).unwrap_or_else(|error| panic!("{function}: {error}"));
    }
}

const LOOPS: &str = "pub fn typed(p: &mut Option<u32>) { *p = None; }
pub fn bytes(p: &mut Option<u32>) { }
pub fn stores(p: &mut Option<u32>, n: u32) { let mut i = 0u32; while i < n { *p = None; i += 1; } }
pub fn calls(p: &mut Option<u32>, n: u32) { let mut i = 0u32; while i < n { typed(p); i += 1; } }
pub fn lends(p: &mut Option<u32>, n: u32) { let mut i = 0u32; while i < n { typed(p); i += 1; } bytes(p); }
";

/// The head of a loop stands for every pass: bytes written before the loop are
/// not known written after one that stores such a value over them.
#[test]
fn a_loop_that_stores_an_enum_leaves_its_bytes_unwritten() {
    let roots =
        ["typed", "bytes", "stores", "calls", "lends"].map(|root| format!("borrow::{root}"));
    let p = generic_layouts::project(LOOPS, &roots);
    let prepared = p.prepared().unwrap();
    let check = |name: &str, contract: &str, owned: &str| {
        let sidecar = format!(
            "verifying \"borrow.rs\";
fn borrow::typed(p: &mut Option<u32>) {{ owns *p; ensures *p == Option<uint32>::None; }}
fn borrow::bytes(p: &mut Option<u32>) {{ views (p as (uint8 *))[0..8]; ensures 0 == 0; }}
fn borrow::{name}(p: &mut Option<u32>, n: u32) {{ {contract} ensures 0 == 0; }} by {{
    step_until(loop(0).entry);
    loop {{ {owned} invariant i <= n; decreases n - i; }}
    step_until(function.exit);
    close();
}}
"
        );
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).map(|_| ())
    };
    let written = "owns (p as (uint8 *))[0..8]; requires aligned(p, 4);";
    for (name, contract, owned, message) in [
        ("stores", written, "owns *p;", "has not initialized"),
        (
            "calls",
            written,
            "",
            "the loop body leaves memory uninitialized",
        ),
        ("calls", written, "owns *p;", "has not initialized"),
        ("lends", "owns *p;", "", "not initialized every byte"),
    ] {
        let error = check(name, contract, owned)
            .err()
            .unwrap_or_else(|| panic!("a false claim must fail: {name} {contract} {owned}"));
        let rendered = format!("{error:?} {error}");
        assert!(rendered.contains(message), "{name} {owned}: {rendered}");
    }
    for (name, contract, owned) in [
        ("stores", "owns *p;", ""),
        ("stores", "owns *p;", "owns *p;"),
        ("calls", "owns *p;", ""),
        ("calls", "owns *p;", "owns *p;"),
    ] {
        check(name, contract, owned)
            .unwrap_or_else(|error| panic!("{name} {contract} {owned}: {error}"));
    }
}

const GENERIC: &str = "pub fn shrink<T: Copy>(o: &mut Option<T>) { *o = None; }
pub fn peek<T: Copy>(o: &Option<T>) -> bool { match *o { Some(_) => true, None => false } }
pub fn repeated<T: Copy>(x: T, n: u32) -> bool {
    let mut o = Some(x);
    let mut i = n;
    while i > 0 { peek(&o); shrink(&mut o); i -= 1; }
    peek(&o)
}
pub fn boxed<U>(x: Option<Box<U>>) -> Vec<Option<Box<U>>> { let mut v = Vec::new(); v.push(x); v }
";

/// A clause at a value's own type asks for the value and not its bytes, in a
/// loop too, and marking a box's bytes when it is opened changes no value.
#[test]
fn a_generic_value_is_still_written_and_unchanged_at_its_own_type() {
    let roots = ["repeated", "boxed"].map(|root| format!("borrow::{root}"));
    let p = generic_layouts::project(GENERIC, &roots);
    let prepared = p.prepared().unwrap();
    let check = |peek: &str| {
        let sidecar = format!(
            "import click::rust::vec;
verifying \"borrow.rs\";
fn borrow::shrink<T>(o: &mut Option<T>) {{ owns *o; ensures *o == Option<T>::None; }}
fn borrow::peek<T>(o: &Option<T>) -> bool {{ {peek} ensures result == result; }}
fn borrow::repeated<T>(x: T, n: u32) -> bool {{ ensures result == result; }} by {{
    step_until(loop(0).entry);
    loop {{ decreases i; }}
    step_until(function.exit);
}}
fn borrow::boxed<U>(x: Option<Box<U>>) -> Vec<Option<Box<U>>> {{ ensures result == result; }} by {{
    step_until(statement(1).call(0).entry);
    match x {{
        Option::Some(b) => {{
            unfold(Option<Box<U>>(x));
            unfold(Box<U>(b));
            have separate(Vec<Option<Box<U>>>(v), memory((b as (uint8*))[0..sizeof(U)]));
            have separate(memory(v), memory((b as (uint8*))[0..sizeof(U)]));
            have separate(statement(0).region(3).footprint, memory((b as (uint8*))[0..sizeof(U)]));
            have *b == old(*b);
            fold(Box<U>(b));
            fold(Option<Box<U>>(x));
            step_until(function.exit);
        }},
        Option::None => {{ step_until(function.exit); }},
    }}
}}
"
        );
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).map(|_| ())
    };
    check("views *o;").unwrap_or_else(|error| panic!("{error}"));
    // The same loop does not lend the value's bytes.
    let error = check("views (o as (const uint8 *))[0u64..sizeof(Option<T>)];").unwrap_err();
    let rendered = format!("{error:?} {error}");
    assert!(
        rendered.contains("not initialized every byte"),
        "{rendered}"
    );
}
