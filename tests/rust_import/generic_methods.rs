use super::*;

const SIDECAR: &str = "verifying \"borrow.rs\";

impl<T: Copy> borrow::Cell<T> {
    fn same<U: Copy>(x: U) -> U { ensures result == x; }
}
fn borrow::first(x: u64) -> u64 { ensures result == x; }
fn borrow::signed(x: i64) -> i64 { ensures result == x; }
";

/// A method's own type arguments are part of its instance's name. Without
/// them two instances of one method of `Cell<u32>` were one function at the
/// last call's types, and a wide value came back cut to the narrow type.
#[test]
fn a_generic_method_has_an_instance_at_each_of_its_own_types() {
    let p = Project::new(
        "pub struct Cell<T> { pub held: T }
impl<T: Copy> Cell<T> { pub fn same<U: Copy>(x: U) -> U { x } }
pub fn first(x: u64) -> u64 { let r = Cell::<u32>::same(x); Cell::<u32>::same(3u32); r }
pub fn signed(x: i64) -> i64 { let r = Cell::<u32>::same(x); Cell::<u32>::same(3u32); r }",
    );
    let unit = serde_json::json!({"units": {"borrow": {
        "language": "rust",
        "sources": {"borrow.rs": {}},
        "crate": {"name": "borrow", "edition": "2024", "features": [],
            "roots": ["borrow::first", "borrow::signed"], "files": ["borrow.rs"]},
    }}});
    fs::write(p.project_file(), unit.to_string()).unwrap();
    p.refresh().unwrap();
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    for (function, claim) in [
        ("first", "result == ((x as uint32) as uint64)"),
        ("signed", "result == ((x as uint32) as int64)"),
    ] {
        let head = format!("fn borrow::{function}(");
        let at = SIDECAR.find(&head).unwrap();
        let clause = at + SIDECAR[at..].find("result == x").unwrap();
        let mut invalid = SIDECAR.to_string();
        invalid.replace_range(clause..clause + "result == x".len(), claim);
        let error = verify_rust_function(&invalid, &prepared, &format!("borrow::{function}"))
            .expect_err("the wide value is not cut to 32 bits");
        let report = error.report();
        assert!(
            report.contains(&format!("(in borrow::{function})")),
            "{report}"
        );
    }
}

const METHODS: &str = "pub struct Cell<T> { pub held: T, pub count: u32 }
impl<T: Copy> Cell<T> {
    pub fn held_beside<U: Copy>(&self, x: U) -> T { let _ = x; self.held }
    pub fn beside_held<U: Copy>(&self, x: U) -> U { x }
    pub fn through<V: Copy>(&self, x: V) -> V { self.beside_held(x) }
    pub fn at_held(&self) -> T { self.beside_held(self.held) }
}
pub struct Plain { pub tag: u32 }
impl Plain { pub fn keep<U>(&self, x: U) -> U { x } pub fn finish<U>(&self, x: U) -> u32 { let _y = x; 5 } }
pub fn field(c: &Cell<u32>) -> u32 { c.held_beside(7u8) }
pub fn argument(c: &Cell<u32>) -> u8 { c.beside_held(7u8) }
pub fn nested(c: &Cell<u32>) -> u64 { c.through(9u64) }
pub fn at_field(c: &Cell<u32>) -> u32 { c.at_held() }
pub fn owner(p: &Plain, b: Box<u32>) -> Box<u32> { p.keep(3u8); p.keep(b) }
pub fn finished(p: &Plain, b: Box<u32>) -> u32 { p.finish(b) + p.finish(1u32) }";

const METHOD_SIDECAR: &str = "verifying \"borrow.rs\";

impl<T: Copy> borrow::Cell<T> {
    fn held_beside<U: Copy>(&self, x: U) -> T { views *self; ensures result == self.held; }
    fn beside_held<U: Copy>(&self, x: U) -> U { views *self; ensures result == x; }
    fn through<V: Copy>(&self, x: V) -> V { views *self; ensures result == x; }
    fn at_held(&self) -> T { views *self; ensures result == self.held; }
}
impl borrow::Plain {
    fn keep<U>(&self, x: U) -> U { views *self; ensures result == x; }
    fn finish<U>(&self, x: U) -> u32 { views *self; requires Destruct::ready<U>(x); ensures result == 5u32; }
}
fn borrow::field(c: &borrow::Cell<u32>) -> u32 { views *c; ensures result == c.held; }
fn borrow::argument(c: &borrow::Cell<u32>) -> u8 { views *c; ensures result == 7u8; }
fn borrow::nested(c: &borrow::Cell<u32>) -> u64 { views *c; ensures result == 9u64; }
fn borrow::at_field(c: &borrow::Cell<u32>) -> u32 { views *c; ensures result == c.held; }
fn borrow::owner(p: &borrow::Plain, b: Box<u32>) -> Box<u32> { views *p; ensures result == b; }
fn borrow::finished(p: &borrow::Plain, b: Box<u32>) -> u32 { views *p; ensures result == 10u32; }
";

/// A contract of a method with type parameters is written out at each pair
/// of the impl's and the method's own arguments, with a `self` receiver, for
/// an owned argument and in an impl without parameters too.
#[test]
fn a_generic_method_contract_is_written_at_both_argument_lists() {
    let p = Project::new(METHODS);
    let roots = [
        "field", "argument", "nested", "at_field", "owner", "finished",
    ]
    .map(|root| format!("borrow::{root}"));
    let unit = serde_json::json!({"units": {"borrow": {
        "language": "rust",
        "sources": {"borrow.rs": {}},
        "crate": {"name": "borrow", "edition": "2024", "features": [],
            "roots": roots, "files": ["borrow.rs"]},
    }}});
    fs::write(p.project_file(), unit.to_string()).unwrap();
    p.refresh().unwrap();
    fs::write(p.root.join("borrow.click"), METHOD_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(METHOD_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    for (function, before, after) in [
        ("field", "result == c.held", "result == 7u32"),
        ("at_field", "result == c.held", "result == c.count"),
        // The box the call takes comes back once.
        ("owner", "ensures", "produces Box<u32>(b); ensures"),
    ] {
        let head = format!("fn borrow::{function}(");
        let at = METHOD_SIDECAR.find(&head).unwrap();
        let clause = at + METHOD_SIDECAR[at..].find(before).unwrap();
        let mut invalid = METHOD_SIDECAR.to_string();
        invalid.replace_range(clause..clause + before.len(), after);
        let error = verify_rust_function(&invalid, &prepared, &format!("borrow::{function}"))
            .expect_err("a false claim about a generic method's call must be refused");
        let report = error.report();
        assert!(
            report.contains(&format!("(in borrow::{function})")),
            "{report}"
        );
    }
}
