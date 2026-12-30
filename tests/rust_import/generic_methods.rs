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
