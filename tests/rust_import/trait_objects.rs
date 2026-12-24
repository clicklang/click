use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/trait-objects/shapes.click");

fn trait_objects_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/trait-objects");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p
}

/// `text` without the written proof of `area_twice`'s default body, which an
/// interface file cannot hold.
fn without_default_method_proof(text: &str) -> String {
    let start = text.find(" by {\n        step_until").unwrap();
    let end = start + text[start..].find("\n    }\n").unwrap() + "\n    }".len();
    format!("{}{}", &text[..start], &text[end..])
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 14s in the parallel gate"]
fn rust_trait_implementations_use_an_imported_object_model() {
    use click::surface::{
        ClickModuleSource, ClickProject, ProgramInputs, verify_project_functions,
    };

    let p = trait_objects_project();
    let prepared = p.prepared().unwrap();
    let start = SIDECAR.find("trait trait_objects::Shape {").unwrap();
    let end = start + SIDECAR[start..].find("\n}").unwrap() + "\n}".len();
    let (head, body) = SIDECAR[start..end].split_once('\n').unwrap();
    let (model, methods) = body.split_once('\n').unwrap();
    let model = format!("{head}\n{model}\n}}");
    let methods = without_default_method_proof(methods);
    let interface = format!("import \"model.interface.click\";\n{head}\n{methods}");
    let sidecar = format!(
        "import \"shape.interface.click\";\n{}{}",
        &SIDECAR[..start],
        &SIDECAR[end..],
    );
    let verify = |sidecar: &str| {
        let project = ClickProject::new(
            "borrow.click",
            [
                ClickModuleSource::new(
                    "borrow.click",
                    sidecar,
                    ["shape.interface.click".to_string()],
                ),
                ClickModuleSource::new(
                    "shape.interface.click",
                    interface.as_str(),
                    ["model.interface.click".to_string()],
                ),
                ClickModuleSource::new("model.interface.click", model.as_str(), []),
            ],
        );
        verify_project_functions(
            &project,
            &ProgramInputs::program(&prepared),
            [
                "__rust_q_T36___rust_q_I13_trait_objects_I6_Circle_R35___rust_q_I13_trait_objects_I5_Shape_I4_area".to_string(),
                "__rust_q_T36___rust_q_I13_trait_objects_I6_Square_R35___rust_q_I13_trait_objects_I5_Shape_I3_set".to_string(),
                "__rust_q_I13_trait_objects_I7_dynamic".to_string(),
            ],
        )
    };
    verify(&sidecar).unwrap_or_else(|error| panic!("{}", error.report()));

    let invalid = sidecar.replace("self.radius + self.radius", "self.radius");
    let error = verify(&invalid).expect_err("the implementation must prove the imported guarantee");
    let report = click::languages::rust::names::display_rust_names(&error.report()).into_owned();
    assert!(report.contains("::area)`"), "{report}");
}

// A trait's `function`s are its object's state. An interface reads them of
// the object a `&self`, bound-parameter, or `&dyn` reference holds, shared or
// mutable; each implementation defines them from its own fields and is
// verified on its memory against the interface read through those
// definitions; and a caller that passes a struct as the object knows the
// struct's definitions, keeps its other fields across a shared call, and
// after a mutable call knows only what the interface says of the new state.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 13s in the parallel gate"]
fn charon_trait_object_functions_are_defined_per_implementation() {
    let p = trait_objects_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // Retain the full positive and declaration-completeness checks.
    for (before, after, expected) in [
        // An implementation's definition must make its body meet the
        // interface's guarantee.
        (
            "function size(self) -> i32 { self.radius + self.radius }",
            "function size(self) -> i32 { self.radius }",
            "message: (in <trait_objects::Circle as trait_objects::Shape>::area)`",
        ),
        // An implementation that refuses a call the interface allows.
        (
            "    function size(self) -> i32 { self.side }\n    fn area(&self, scale: i32) -> i32 {\n    }",
            "    function size(self) -> i32 { self.side }\n    fn area(&self, scale: i32) -> i32 {\n        requires 0 <= scale and scale <= 50;\n        requires 0 <= self.side and self.side <= 100;\n    }",
            "message: `<trait_objects::Square as trait_objects::Shape>::area` does not refine",
        ),
        // A caller knows the definition of the struct it passes.
        (
            "    ensures result == 4 + scale;",
            "    ensures result == 3 + scale;",
            "fn trait_objects::through_dyn(scale: i32) -> i32 {\n    requires 0 <= scale and scale <= 100;\n    ‸ensures result == 3 + scale;",
        ),
        (
            "statement(1).call(0).receiver.binding",
            "statement(1).call(0).argument(0).binding",
            "message: does not perform a checked reference binding",
        ),
        // A mutable call may change the object: a caller lending the struct
        // gets fields the new size determines, not the fields it lent.
        (
            "fn trait_objects::reset_square(half: i32) -> i32 {\n    requires 0 <= half and half <= 50;\n    ensures result == half + half;",
            "fn trait_objects::reset_square(half: i32) -> i32 {\n    requires 0 <= half and half <= 50;\n    ensures result == 1;",
            "ensures result == 1;",
        ),
        // A `&mut self` implementation must establish the interface's new
        // state from its own.
        (
            "        ensures size(self) == half + half;",
            "        ensures size(self) == half;",
            "message: ::set)`",
        ),
        // A caller of the default method can use only its declared guarantee.
        // Weakening that guarantee, to another the body meets, leaves the
        // caller's result unproved.
        (
            "        ensures result == size(self) + scale + scale;",
            "        ensures scale <= 50;",
            "ensures result == 3 + scale + scale;",
        ),
        // A shared call lends the struct: the caller keeps the fields the
        // trait's functions do not read, and only their values.
        (
            "fn trait_objects::tag_after_dyn(scale: i32) -> i32 {\n    requires 0 <= scale and scale <= 100;\n    ensures result == 7;",
            "fn trait_objects::tag_after_dyn(scale: i32) -> i32 {\n    requires 0 <= scale and scale <= 100;\n    ensures result == 8;",
            "ensures result == 8;",
        ),
        // Every implementation defines each of the trait's functions.
        (
            "    function size(self) -> i32 { self.side }\n",
            "",
            "message: defines it for its type",
        ),
    ] {
        assert!(SIDECAR.contains(before), "{before}");
        let invalid = SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a definition or call the interface does not justify must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = match expected.strip_prefix("message: ") {
            Some(text) => text.to_string(),
            None => claims::named_in_failure(&invalid, &prepared, expected),
        };
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 24s in the parallel gate"]
fn charon_trait_objects_tools_recheck_expanded_certificates() {
    let p = trait_objects_project();
    let line_after_release = SIDECAR
        .lines()
        .enumerate()
        .find(|(_, line)| line.contains("step(statement(1).call(0).argument(0).binding.release,"))
        .map(|(index, _)| (index + 2).to_string())
        .expect("the through_bound proof releases its shared binding");
    let trace = p.cli(&[
        "verify",
        "--locked",
        "--trace-proof",
        "trait_objects::through_bound",
        "--trace-to",
        &line_after_release,
    ]);
    assert!(trace.status.success(), "{trace:?}");
    let trace = String::from_utf8(trace.stdout).unwrap();
    let loan =
        r#"Rust shared reference loan ("trait_objects::Square", "trait_objects::Shape")(&square)"#;
    for change in ["gained", "lost"] {
        assert!(
            trace.contains(&format!("resource {change}: owns {loan}")),
            "{trace}"
        );
    }
    assert!(!trace.contains("__lent"), "{trace}");
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("fn trait_objects::dynamic(shape: &dyn trait_objects::Shape, scale: i32) -> i32 {\n    requires 0 <= scale and scale <= 100;\n    requires 0 <= size(shape) and size(shape) <= 100;\n    ‸ensures result == size(shape) + scale;"),
            "--in-place",
        ],
    );
    let expanded = fs::read_to_string(p.root.join("borrow.click")).unwrap();
    assert!(expanded.contains("object_resource(shape).size"));
    for claim in [
        "fn trait_objects::total<T: trait_objects::Shape>(shape: &T, scale: i32) -> i32 {\n    requires 0 <= scale and scale <= 100;\n    requires 0 <= size(shape) and size(shape) <= 100;\n    ‸ensures result == size(shape) + scale;",
        "ensures result == 4 + scale;\n} ‸by {",
        "for trait_objects::Circle {\n    function size(self) -> i32 { self.radius + self.radius }\n    fn area(&self, scale: i32) -> i32 {\n    ‸}",
        "for trait_objects::Square {\n    function size(self) -> i32 { self.side }\n    fn area(&self, scale: i32) -> i32 {\n    }\n    fn set(&mut self, half: i32) {\n    ‸}",
        "fn trait_objects::reset_square(half: i32) -> i32 {\n    requires 0 <= half and half <= 50;\n    ‸ensures result == half + half;",
        // The default method interface has no standalone proof site; expand its caller.
        "ensures result == 3 + scale + scale;\n} ‸by {",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    let verification = p.cli(&["verify"]);
    assert!(verification.status.success(), "{verification:?}");
    let report = String::from_utf8(verification.stdout).unwrap();
    assert!(report.contains("trait_objects::Shape::area"), "{report}");
    assert!(
        !report.contains("__pack") && !report.contains("__unpack"),
        "{report}"
    );
    let expanded = fs::read_to_string(p.root.join("borrow.click")).unwrap();
    assert!(expanded.contains(".receiver.binding"));
    assert!(expanded.contains(".argument(0).binding.release"));
    assert!(!expanded.contains("__pack") && !expanded.contains("__unpack"));
}

const RESOURCE_SIDECAR: &str = include_str!("../../design/charon-trial/resource-state/slots.click");

// An inline `match` over a held resource's field refines itself: the
// implementation inherits the clause, and its lowering's arm binders differ
// only in numbering from the interface's.
#[test]
fn charon_inline_match_over_a_held_resource_field_refines_itself() {
    let p = Project::from_fixture("design/charon-trial/resource-state");
    fs::write(p.root.join("borrow.click"), RESOURCE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    for (method, before, after) in [
        (
            "take_or",
            "        ensures result == value_or(old(item(self)), fallback);",
            "        ensures result == (match old(item(self)) { Option::Some(v) => v, Option::None => fallback });",
        ),
        (
            "put",
            "        ensures item(self) == Option<T>::Some(x);",
            "        ensures item(self) == Option<T>::Some(x);\n        ensures x == (match item(self) { Option::Some(v) => v, Option::None => x });",
        ),
    ] {
        assert!(RESOURCE_SIDECAR.contains(before), "{before}");
        let sidecar = RESOURCE_SIDECAR.replacen(before, after, 1);
        // The separate positive resource-state test checks the complete fixture.
        // This regression checks the implementation inheriting the rewritten clause.
        let implementation = sidecar
            .find("impl resource_state::Store<u32> for resource_state::Slot {")
            .unwrap();
        let method_head = format!("fn {method}(");
        let end = implementation
            + sidecar[implementation..].find(&method_head).unwrap()
            + method_head.len();
        verify_rust_proof_after(&sidecar, &prepared, &sidecar[implementation..end])
            .unwrap_or_else(|error| panic!("{after}: {error:?}"));
    }
}

// An implementation whose object's state is not in its struct names the
// resource holding it, `resource state: boxed(self.item);`, and defines the
// trait's functions from that resource's fields. Its methods hold the
// resource beside the struct's memory; a caller's pack hands both to the
// object, and its unpack returns a new instance the caller's `owns` binder
// takes at its exit.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5.7s in the parallel gate"]
fn charon_trait_functions_are_defined_from_a_held_resource() {
    let p = Project::from_fixture("design/charon-trial/resource-state");
    fs::write(p.root.join("borrow.click"), RESOURCE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(RESOURCE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (head, before, after, expected) in [
        // The definition binds the implementation's methods.
        (
            "fn put(&mut self, x: u32) {",
            "function item(self) -> Option<u32> { state.value }",
            "function item(self) -> Option<u32> { Option<u32>::None }",
            "message: (in <resource_state::Slot as resource_state::Store<u32>>::put)`",
        ),
        // A caller knows what the interface says of the value it lent.
        (
            "fn resource_state::through(",
            "fn resource_state::through(slot: &mut resource_state::Slot, x: u32) -> u32 {\n    owns *slot;\n    owns state: boxed(slot.item);\n    ensures result == x;",
            "fn resource_state::through(slot: &mut resource_state::Slot, x: u32) -> u32 {\n    owns *slot;\n    owns state: boxed(slot.item);\n    ensures result == x + 1;",
            "ensures result == x + 1;",
        ),
        // The resource it gets back holds the object's final state.
        (
            "fn resource_state::through_dyn(",
            "fn resource_state::through_dyn(slot: &mut resource_state::Slot, x: u32) -> u32 {\n    owns *slot;\n    owns state: boxed(slot.item);\n    ensures result == x;\n    ensures state.value == Option<u32>::None;",
            "fn resource_state::through_dyn(slot: &mut resource_state::Slot, x: u32) -> u32 {\n    owns *slot;\n    owns state: boxed(slot.item);\n    ensures result == x;\n    ensures state.value == Option<u32>::Some(x);",
            "ensures state.value == Option<u32>::Some(x);",
        ),
    ] {
        assert!(RESOURCE_SIDECAR.contains(before), "{before}");
        let invalid = RESOURCE_SIDECAR.replacen(before, after, 1);
        let error = verify_rust_proof_after(&invalid, &prepared, head)
            .expect_err("a claim the held resource does not justify must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = match expected.strip_prefix("message: ") {
            Some(text) => text.to_string(),
            None => claims::named_in_failure(&invalid, &prepared, expected),
        };
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

// A default method's contract is proved of its body whether its proof is
// written or omitted. It was only assumed when omitted, so a caller could
// use a contract the body does not meet.
#[test]
fn charon_a_default_method_contract_without_a_proof_is_still_checked() {
    let p = trait_objects_project();
    let prepared = p.prepared().unwrap();
    let models = &SIDECAR[..SIDECAR
        .find("// A reference to a bound type parameter")
        .unwrap()];
    let omitted = without_default_method_proof(models);
    let verify = |contract: &str| {
        let clause = "ensures result == size(self) + scale + scale;";
        assert!(omitted.contains(clause));
        ProgramVerificationSession::new_program_prepared(
            &omitted.replacen(clause, contract, 1),
            &prepared,
        )
        .map(|_| ())
        .map_err(|error| {
            click::languages::rust::names::display_rust_names(&error.report()).into_owned()
        })
    };
    verify("ensures scale <= 50;").unwrap_or_else(|error| panic!("{error}"));
    let error = verify("ensures result == size(self) + 101;").unwrap_err();
    assert!(
        error.contains("trait_objects::Shape::area_twice"),
        "{error}"
    );
}
