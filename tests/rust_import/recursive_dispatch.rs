use super::*;

const SOURCE: &str =
    include_str!("../../design/charon-trial/gate-fixtures/recursive-dispatch/borrow.rs");

const DISPATCH: &str = r#"verifying "borrow.rs";

trait borrow::Shape {
    fn area(&self, scale: i32) -> i32 { ensures 0 == 1; }
}
impl borrow::Shape for borrow::Looping {
    fn area(&self, scale: i32) -> i32 { ensures 0 == 1; }
}
fn borrow::total<S: borrow::Shape>(shape: &S, scale: i32) -> i32 { ensures 0 == 1; }

trait borrow::Holder<T> {
    fn get(&self, x: T) -> i32 { ensures 0 == 1; }
}
impl<T: Copy> borrow::Holder<T> for borrow::Wrap {
    fn get(&self, x: T) -> i32 { ensures 0 == 1; }
}
fn borrow::peek<H: borrow::Holder<u32>>(holder: &H) -> i32 { ensures 0 == 1; }

fn borrow::ping<T: Copy>(x: T, n: i32) -> i32 { ensures 0 == 1; }
fn borrow::pong<T: Copy>(x: T, n: i32) -> i32 { ensures 0 == 1; }

trait borrow::Level {
    fn level(&self, scale: i32) -> i32 { ensures result == 7; }
}
impl borrow::Level for borrow::Seven {
    fn level(&self, scale: i32) -> i32 { ensures result == 7; }
}
fn borrow::seven<T: Copy>(x: T) -> i32 { ensures result == 7; }
fn borrow::measure<L: borrow::Level>(level: &L, scale: i32) -> i32 { ensures result == 7; }

contract fn Answers(n: i32) -> i32 { ensures result == 7; }
fn borrow::relay<T: Copy>(x: T, f: fn(i32) -> i32, n: i32) -> i32 {
    requires Answers(f);
    ensures result == 7;
}
fn borrow::handed(n: i32) -> i32 { ensures result == 7; }
fn borrow::given(n: i32) -> i32 { ensures result == 7; }
fn borrow::relays(n: i32) -> i32 { ensures result == 7; }
"#;

fn item(name: &str) -> String {
    click::languages::rust::names::qualified_name(["borrow", name])
}

fn method(record: &str, trait_name: &str, method: &str) -> String {
    click::languages::rust::names::trait_method_name(&item(record), trait_name, method)
}

fn verify(sidecar: &str, functions: Vec<String>) -> Result<(), String> {
    use click::surface::{
        ClickModuleSource, ClickProject, ProgramInputs, verify_project_functions,
    };

    let p = gate_fixtures::project("recursive-dispatch", SOURCE);
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let project = ClickProject::new(
        "borrow.click",
        [ClickModuleSource::new("borrow.click", sidecar, [])],
    );
    let prepared = p.prepared().unwrap();
    let inputs = ProgramInputs::program(&prepared);
    let verified = verify_project_functions(&project, &inputs, functions);
    verified.map(|_| ()).map_err(|error| {
        let report = error.report().to_string();
        click::languages::rust::names::display_rust_names(&report).into_owned()
    })
}

// A trait method's interface and a generic function's instance have no body
// of their own, but a call to one executes a verified body. A body that makes
// the same call again never returns, so each function on such a cycle would
// prove `0 == 1` by its own contract.
#[track_caller]
fn refused(cycle: Vec<String>, call: &str) {
    let report = verify(DISPATCH, cycle).expect_err("recursion no measure ranks must be refused");
    let expected =
        format!("the call to `{call}` can execute a body that makes the same call again");
    assert!(report.contains(&expected), "{report}");
}

#[test]
fn recursion_through_a_trait_method_interface_is_refused() {
    refused(
        vec![method("Looping", &item("Shape"), "area"), item("total")],
        "borrow::Shape::area",
    );
}

// The implementation is `Holder<T>`'s, and the call names `Holder<u32>`.
#[test]
fn recursion_through_a_generic_trait_instance_is_refused() {
    use click::languages::rust::names::{push_type_argument, scoped_parameter};
    // Select the imported implementation by the key of its T: Copy.
    let mut holder = item("Holder");
    push_type_argument(&mut holder, &scoped_parameter("T", true));
    refused(
        vec![method("Wrap", &holder, "get"), item("peek")],
        "borrow::Holder<u32>::get",
    );
}

#[test]
fn recursion_through_generic_function_instances_is_refused() {
    refused(vec![item("ping"), item("pong")], "borrow::pong<u32>");
}

// `handed` passes itself to an instance of `relay`, whose body calls it.
#[test]
fn recursion_through_a_pointer_a_generic_function_calls_is_refused() {
    refused(vec![item("handed"), item("relay")], "borrow::relay<i32>");
}

fn returning() -> Vec<String> {
    vec![
        method("Seven", &item("Level"), "level"),
        item("seven"),
        item("measure"),
        item("relay"),
        item("given"),
        item("relays"),
    ]
}

// The same kinds of call, where the body reached returns.
#[test]
fn calls_through_an_interface_and_an_instance_that_return_verify() {
    verify(DISPATCH, returning()).unwrap_or_else(|report| panic!("{report}"));
}

// A call through the interface promises to return, so an implementation that
// need not cannot stand behind it.
#[test]
fn a_diverging_implementation_does_not_refine_a_returning_interface() {
    let head = "impl borrow::Level for borrow::Seven {\n    fn level(&self, scale: i32) -> i32 ";
    assert!(DISPATCH.contains(head));
    let marked = DISPATCH.replacen(head, &format!("{head}diverges "), 1);
    let report = verify(&marked, returning()).expect_err("the marker must be refused");
    assert!(
        report.contains("does not refine the trait method interface `borrow::Level::level`")
            && report.contains("the interface promises that a call returns"),
        "{report}"
    );
}
