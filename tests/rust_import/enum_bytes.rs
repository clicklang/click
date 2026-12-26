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
