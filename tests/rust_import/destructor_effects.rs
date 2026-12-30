use super::*;

const DESTRUCTOR_EFFECTS: &str =
    include_str!("../../design/charon-trial/destructor-effects/values.click");

#[test]
fn charon_generic_destructor_effects_select_the_dropped_inputs() {
    use click::languages::rust::names::display_rust_names;

    let p = Project::from_fixture("design/charon-trial/destructor-effects");
    fs::write(p.root.join("borrow.click"), DESTRUCTOR_EFFECTS).unwrap();
    let prepared = p.prepared().unwrap();
    let export = prepared.export();
    let drops = &export.generic_drops;
    assert_eq!(drops.len(), 4);
    for (function, positions) in [
        ("discard", &[0][..]),
        ("keep_first", &[1]),
        ("expire", &[0, 1]),
        ("choose", &[0, 1]),
    ] {
        let prefix = format!("destructor_effects::{function}<");
        let (name, inputs) = drops
            .iter()
            .find(|(name, _)| display_rust_names(name).starts_with(&prefix))
            .unwrap_or_else(|| panic!("missing {prefix} in {drops:?}"));
        let instance = export.functions.iter().find(|f| f.name == *name).unwrap();
        let expected = positions
            .iter()
            .map(|&index| {
                let ty = instance.parameters[index]
                    .value_type
                    .resource_type_name()
                    .unwrap();
                (index, ty)
            })
            .collect::<std::collections::BTreeMap<_, _>>();
        assert_eq!(inputs, &expected);
        assert!(instance.mir.is_none());
        assert!(instance.instance_of.is_some());
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: generic drops, guards, callbacks and expanded proofs"]
fn charon_generic_destructor_effects_follow_moves_and_calls() {
    let source = DESTRUCTOR_EFFECTS;
    let prepared = replay_rust_functions(
        "destructor-effects",
        source,
        &[
            "pass",
            "swap",
            "discard",
            "keep_first",
            "expire",
            "choose",
            "relay",
            "exchange",
            "clear",
            "select",
            "finish",
            "choose_ready",
        ],
    );
    for (function, before, after) in [
        (
            "clear",
            "Option::Some(x) => (x != destructor_effects::Cleanup<T>::Pending),",
            "Option::Some(x) => true,",
        ),
        (
            "select",
            "j < vec::len(a) implies match vec::get(a, j)",
            "j < vec::len(b) implies match vec::get(b, j)",
        ),
        (
            "finish",
            "requires x != destructor_effects::Cleanup<U>::Pending;",
            "",
        ),
        (
            "finish",
            "Option::Some(v) => (v != destructor_effects::Cleanup<U>::Pending),",
            "Option::Some(v) => true,",
        ),
        (
            "choose_ready",
            "requires a != destructor_effects::Cleanup<A>::Pending;",
            "",
        ),
        (
            "choose_ready",
            "requires b != destructor_effects::Cleanup<A>::Pending;",
            "",
        ),
    ] {
        let invalid = source.replacen(before, after, 1);
        assert_ne!(invalid, source);
        let head = format!("fn destructor_effects::{function}<");
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("a consumed value needs its own guard");
        assert!(
            error.report().contains("precondition clause"),
            "{function}: {}",
            error.report()
        );
    }
    // A satisfied value guard grants no ownership after the drop.
    let clear = "fn destructor_effects::clear<T>(v: Vec<Option<destructor_effects::Cleanup<T>>>) {";
    let retain = source.replace(
        clear,
        &format!("{clear}\n    owns Vec<Option<destructor_effects::Cleanup<T>>>(v);"),
    );
    let error = verify_rust_proof_after(&retain, &prepared, "fn destructor_effects::clear<")
        .expect_err("discard cannot hand back the consumed vector");
    assert!(
        error.report().contains("missing resource fact"),
        "{}",
        error.report()
    );

    let missing = source.replace("fn destructor_effects::discard<T>(x: T) {\n}", "");
    let error = verify_rust_proof_after(&missing, &prepared, "fn destructor_effects::clear<")
        .expect_err("a plain alias would lose the specialized guard");
    assert!(
        error
            .report()
            .contains("missing generic contract for destructor effects"),
        "{}",
        error.report()
    );
    assert_eq!(
        error.verification_diagnostic().outcome(),
        click::surface::VerificationOutcome::ContractError
    );
    let directory = "design/charon-trial/destructor-effects";
    let records = check_rust_round_trip(directory, "values.click");
    assert!(
        records
            .lines()
            .any(|row| row.contains("Pending") && row.contains("vec::get"))
    );
    let p = Project::from_fixture(directory);
    let output = Command::new(env!("CARGO_BIN_EXE_click"))
        .args(["verify", "--locked"])
        .arg(p.root.join("values.click"))
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    for function in ["clear", "select"] {
        let prefix = format!("assumptions: destructor_effects::{function} ->");
        let line = report
            .lines()
            .find(|line| line.starts_with(&prefix))
            .unwrap_or_else(|| panic!("no assumptions for {function}: {report}"));
        assert!(
            line.contains("Vec::drop<") && line.contains("Box::drop<T>"),
            "{line}"
        );
    }
    for function in ["relay", "exchange"] {
        let prefix = format!("assumptions: destructor_effects::{function} ->");
        assert!(
            !report
                .lines()
                .any(|line| line.starts_with(&prefix) && line.contains("::drop<")),
            "{report}"
        );
    }
}

#[cfg(not(feature = "fast-gate"))]
fn project(body: &str) -> Project {
    const GUARD: &str = "pub struct Guard<'a> { slot: &'a mut i32 }
        impl Drop for Guard<'_> { fn drop(&mut self) { *self.slot = 42; } }
        pub struct Held { cell: Box<u32> }
        pub fn discard<T>(x: T) { let _ = x; }
        pub fn set<T>(r: &mut T, x: T) { *r = x; }
        pub struct Wrap<T> { value: T }
        pub enum Cleanup<T> { First(Box<T>), Last(Box<T>) }
        impl<T> Drop for Cleanup<T> { fn drop(&mut self) {} }
        pub enum Envelope<U> { First(Cleanup<U>), Other }
    ";
    let p = Project::isolated(&format!("{GUARD}{body}"));
    fs::write(
        p.project_file(),
        r#"{"units": {"guarded": {"language": "rust", "sources": {"borrow.rs": {}},
                "crate": {"name": "guarded", "edition": "2021", "features": [],
                    "roots": ["guarded::caller"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction of generic destructor effects"]
fn charon_generic_code_refuses_unaccounted_destructor_effects() {
    for (body, instance) in [
        (
            "pub fn caller(slot: &mut i32) { *slot = 5; discard(Guard { slot }); }",
            "`Guard`",
        ),
        (
            "pub fn caller(slot: &mut i32) { *slot = 5; discard(Box::new(Guard { slot })); }",
            "`Box<Guard",
        ),
        (
            "pub fn caller(slot: &mut i32) { *slot = 5; let w = Wrap { value: Guard { slot } }; }",
            "`Guard`",
        ),
        (
            "pub fn caller(x: u32) { discard(Held { cell: Box::new(x) }); }",
            "`Held`",
        ),
        // The unused default could be dropped within this library call.
        (
            "pub fn caller<T>(x: Option<Cleanup<T>>, y: Cleanup<T>) -> Cleanup<T> {
                x.unwrap_or(y)
            }",
            "`Cleanup<T>`",
        ),
    ] {
        let error = project(body).refresh().unwrap_err();
        assert!(
            error.contains(&format!("type parameter instantiated at {instance}")),
            "{body}: {error}"
        );
    }

    // A write or an opaque call can change which value gets dropped.
    // A recursive edge has no summary to supply its missing effects.
    for body in [
        "pub fn caller(slot: &mut i32, other: &mut i32) {
            *slot = 5;
            let mut g = Guard { slot };
            set(&mut g, Guard { slot: other });
        }",
        "pub fn caller<T>(x: &mut Cleanup<T>, y: Cleanup<T>) { set(x, y); }",
        "fn swap<A>(mut x: A, y: &mut A) { std::mem::swap(&mut x, y); drop(x); }
         pub fn caller<T>(x: Cleanup<T>, y: &mut Cleanup<T>) { swap(x, y); }",
        "fn dispose<A>(x: A) { drop(Some(x)); }
         pub fn caller<T>(x: Cleanup<T>) { dispose(x); }",
        "fn a<A>(x: A, n: u32) { if n > 0 { b(x, n - 1) } }
         fn b<B>(x: B, n: u32) { a(x, n) }
         pub fn caller<T>(x: Cleanup<T>) { b(x, 1) }",
        "fn turn<A>(mut x: A, r: &mut A) -> A { std::mem::swap(&mut x, r); x }
         fn take<B>(x: B, r: &mut B) { let z = turn(x, r); drop(z); }
         pub fn caller<T>(x: Cleanup<T>, r: &mut Cleanup<T>) { take(x, r); }",
        "fn choose<A>(x: Option<A>, y: A) -> A { x.unwrap_or(y) }
         fn relay<B>(x: Option<B>, y: B) -> B { choose(x, y) }
         pub fn caller<T>(x: Option<Cleanup<T>>, y: Cleanup<T>) -> Cleanup<T> { relay(x, y) }",
    ] {
        let error = project(body).refresh().unwrap_err();
        assert!(
            error.contains("generic destructor effect")
                && error.contains("borrow.rs:")
                && error.contains("at call to `guarded::"),
            "{body}: {error}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction of nested owners"]
fn charon_generic_drop_requires_consuming_glue() {
    for ty in [
        "Cleanup<T>",
        "Vec<Cleanup<T>>",
        "Vec<Option<Cleanup<T>>>",
        "Vec<Option<Vec<Cleanup<T>>>>",
        "Vec<Envelope<T>>",
    ] {
        let p = project(&format!("pub fn caller<T>(x: {ty}) {{ discard(x); }}"));
        p.refresh().unwrap_or_else(|e| panic!("{ty}: {e}"));
        let prepared = p.prepared().unwrap();
        let missing = r#"verifying "borrow.rs";
            fn guarded::discard<T>(x: T) {}
        "#;
        let error = ProgramVerificationSession::new_program_prepared(missing, &prepared)
            .err()
            .expect("an abstract drop cannot account for the consuming method");
        assert!(
            error.report().contains("missing consuming Destruct"),
            "{ty}: {}",
            error.report()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: termination through unconditional generic cleanup"]
fn charon_generic_drop_cannot_hide_recursion() {
    // There is no receiver guard or payload here. The dependency on
    // the consuming method must still expose recursion through discard.
    for action in ["", "discard(Flag::Done);"] {
        let p = project(&format!(
            "pub enum Flag {{ Done, Active }}
             impl Drop for Flag {{ fn drop(&mut self) {{ {action} }} }}
             pub fn caller(x: Flag) {{ discard(x); }}"
        ));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let proof = r#"verifying "borrow.rs";
            impl Drop for guarded::Flag {
                fn drop(&mut self) { ensures *self == old(*self); }
            }
            impl Destruct for guarded::Flag {
                fn drop_glue(self) { ensures true; }
            }
            fn guarded::discard<T>(x: T) { ensures true; }
            fn guarded::caller(x: guarded::Flag) { ensures true; }
        "#;
        let result = ProgramVerificationSession::new_program_prepared(proof, &prepared);
        if action.is_empty() {
            result.unwrap_or_else(|error| panic!("{}", error.report()));
        } else {
            let error = result
                .err()
                .expect("discard calls the same destructor again");
            let report = error.report();
            let report = click::languages::rust::names::display_rust_names(&report);
            assert!(
                report.contains("could not certify termination")
                    && report.contains("guarded::discard"),
                "{report}"
            );
        }
    }
}

// Abstract destruction can only consume what the value owns. It cannot
// hide the write to another slot in Guard::drop. A direct call supplies
// the permissions and proves 42. A consuming method can instead account
// for cleanup confined to the value and what it owns.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: moves and separate destructor effects"]
fn charon_generic_drop_tracks_each_type_slot() {
    const GUARD_DROP: &str = r#"verifying "borrow.rs";
        impl Drop for guarded::Guard {
            fn drop(&mut self) {
                requires separate(memory(*self), memory(self.slot[0..1]));
                owns self.slot; owns *self.slot;
                ensures self.slot == old(self.slot); ensures *self.slot == 42;
            }
        }
    "#;
    // The assignment can drop the old B, but only A runs user code.
    // Returning it must not require access to the guard's borrowed slot.
    let p = project(
        "pub fn keep<A, B>(x: A, slot: &mut B, y: B) -> A { *slot = y; x }
         pub fn caller<'a>(x: Box<Guard<'a>>, slot: &mut u32) -> Box<Guard<'a>> {
             keep(x, slot, 5)
         }",
    );
    p.refresh().unwrap();
    let proof = GUARD_DROP.to_owned()
        + "
        fn guarded::keep<A, B>(x: A, slot: &mut B, y: B) -> A {
            owns *slot;
            consumes B(*slot);
            consumes B(y);
            produces B(*slot);
            ensures *slot == y;
            ensures result == x;
        }
        fn guarded::caller(x: Box<guarded::Guard>, slot: &mut u32) -> Box<guarded::Guard> {
            consumes Box<guarded::Guard>(x);
            produces Box<guarded::Guard>(result);
            ensures result == x;
            ensures *slot == 5;
        }";
    ProgramVerificationSession::new_program_prepared(&proof, p.prepared().unwrap())
        .unwrap_or_else(|error| panic!("{}", error.report()));

    let p =
        project("pub fn caller(slot: &mut i32) { *slot = 5; let g = Guard { slot }; drop(g); }");
    p.refresh().unwrap();
    let sidecar = |value: &str| {
        format!("{GUARD_DROP} fn guarded::caller(slot: &mut i32) {{ ensures *slot == {value}; }}")
    };
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar("42"), &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    assert!(ProgramVerificationSession::new_program_prepared(&sidecar("5"), &prepared).is_err());
}
