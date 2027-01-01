use super::*;

#[test]
#[ignore = "nightly: generic drops, guards, callbacks and expanded proofs"]
fn charon_generic_destructor_preconditions_follow_moves_and_calls() {
    let source = include_str!("../../design/charon-trial/destructor-effects/values.click");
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
            "clear_wrapper",
        ],
    );
    let forged = format!(
        "{source}\nspec enum Mark {{ A, B }}\n\
         predicate always(x: Mark) {{ true }}\n\
         instance Destruct<Mark> {{ predicate ready = always; }}"
    );
    let error = verify_rust_proof_after(&forged, &prepared, "fn destructor_effects::clear<")
        .expect_err("a sidecar cannot replace compiler-supplied evidence");
    assert!(
        error.report().contains("supplies instances of `Destruct`"),
        "{error}"
    );
    for (clause, expected) in [
        ("consumes token();", "explicit contract"),
        (
            "requires Destruct::ready<destructor_effects::Cleanup<T>>(self);",
            "recursive Destruct::ready precondition",
        ),
    ] {
        let invalid = source
            .replace(
                "verifying \"values.rs\";",
                "verifying \"values.rs\";\nabstract resource token();",
            )
            .replace(
                "fn drop_glue(self) {",
                &format!("fn drop_glue(self) {{ {clause}"),
            );
        let error = verify_rust_proof_after(&invalid, &prepared, "fn destructor_effects::clear<")
            .expect_err("invalid consuming contract projection");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Type,
            "{error}"
        );
        assert!(error.report().contains(expected), "{error}");
    }
    // The same captured Rust, including the same calls and drop sites.
    // Ownership alone cannot justify discard. Even a stronger-than-needed
    // precondition on pass has to be established by its caller.
    for (function, before, after) in [
        ("discard", "requires Destruct::ready<T>(x);", ""),
        (
            "relay",
            "fn destructor_effects::pass<T>(x: T) -> T {",
            "fn destructor_effects::pass<T>(x: T) -> T { requires Destruct::ready<T>(x);",
        ),
        (
            "keep_first",
            "requires Destruct::ready<U>(second);",
            "requires Destruct::ready<U>(first);",
        ),
        ("expire", "requires Destruct::ready<B>(y);", ""),
        (
            "choose",
            "requires keep_second == true implies Destruct::ready<A>(x);",
            "",
        ),
        (
            "clear",
            "x != destructor_effects::Cleanup<T>::Pending",
            "true",
        ),
        (
            "clear",
            "x == destructor_effects::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p)",
            "true",
        ),
        (
            "select",
            "Destruct::ready<Vec<Option<destructor_effects::Cleanup<T>>>>(a)",
            "Destruct::ready<Vec<Option<destructor_effects::Cleanup<T>>>>(b)",
        ),
        (
            "finish",
            "requires Destruct::ready<destructor_effects::Cleanup<U>>(x);",
            "",
        ),
        (
            "finish",
            "requires Destruct::ready<Option<destructor_effects::Cleanup<U>>>(y);",
            "",
        ),
        (
            "choose_ready",
            "requires keep_b == true implies Destruct::ready<destructor_effects::Cleanup<A>>(a);",
            "",
        ),
        (
            "choose_ready",
            "requires keep_b == false implies Destruct::ready<destructor_effects::Cleanup<A>>(b);",
            "",
        ),
    ] {
        let invalid = source.replacen(before, after, 1);
        assert_ne!(invalid, source);
        let head = format!("fn destructor_effects::{function}<");
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("the call must establish the declared precondition");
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

    let missing = source.replace(
        "fn destructor_effects::discard<T>(x: T) {\n    consumes T(x);\n    requires Destruct::ready<T>(x);\n}",
        "",
    );
    assert_ne!(missing, source);
    let error = verify_rust_proof_after(&missing, &prepared, "fn destructor_effects::clear<")
        .expect_err("a call needs the declared generic contract");
    assert!(error.report().contains("no contract"), "{}", error.report());
    let directory = "design/charon-trial/destructor-effects";
    let records = check_rust_round_trip(directory, "values.click");
    // The report abbreviates the arm after the two binders. Check both
    // call sites here and the inner guard via the mutations above.
    for function in ["clear", "select"] {
        let scope = format!("(in destructor_effects::{function})");
        assert!(
            records.lines().any(|row| row.contains(&scope)
                && row.contains("forall/implies/forall/")
                && row.contains("vec::get")
                && row.contains("vec::len")
                && row.contains("Some(")),
            "no audited live payload for {function}"
        );
    }
    // The wrapper exercises the read of a whole T through a match
    // binding and through a fresh pointer introduced by the call guard.
    for (step, fact) in [
        ("unfold", "contains(Box<T>(b), T("),
        ("intro()", "Destruct::ready<T>"),
    ] {
        assert!(
            records.lines().any(|row| row.starts_with("same\t")
                && row.contains("(in destructor_effects::clear_wrapper)")
                && row.contains(&format!("\t{step}\t"))
                && row.contains(fact)),
            "missing wrapper round trip at {step}"
        );
    }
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
#[ignore = "nightly: live Charon extraction of generic destructor effects"]
fn charon_generic_code_refuses_unaccounted_destructor_effects() {
    // Do not inspect discard to decide whether a given type argument
    // is safe. Its contract requests the consuming operation, and only
    // an explicit memory contract can authorize these destructors.
    for body in [
        "pub fn caller(slot: &mut i32) { *slot = 5; discard(Guard { slot }); }",
        "pub fn caller(slot: &mut i32) { *slot = 5; discard(Box::new(Guard { slot })); }",
        "pub fn caller(values: Vec<Option<Guard<'_>>>) { discard(values); }",
        "pub fn caller(x: u32) { discard(Held { cell: Box::new(x) }); }",
    ] {
        let p = project(body);
        p.refresh().unwrap_or_else(|e| panic!("{body}: {e}"));
        let prepared = p.prepared().unwrap();
        let sidecar = r#"verifying "borrow.rs";
            fn guarded::discard<T>(x: T) { requires Destruct::ready<T>(x); }
        "#;
        let error = ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
            .err()
            .expect("the ownership transfer cannot hide memory effects");
        assert!(
            error.report().contains("explicit memory contract"),
            "{body}: {}",
            error.report()
        );
    }
    // Instantiating Wrap no longer rejects an argument merely because
    // it has Drop. Building a nested aggregate still needs a move event.
    let error = project(
        "pub fn caller(slot: &mut i32) { *slot = 5; let w = Wrap { value: Guard { slot } }; }",
    )
    .refresh()
    .unwrap_err();
    assert!(
        error.contains("aggregate operand without a move event"),
        "{error}"
    );

    // The importer no longer needs whole-input origins. Irrespective of
    // projections, reassignments or recursion, the proof at each drop
    // has to establish the domain of the *current* value.
    for body in [
        "pub fn caller(slot: &mut i32, other: &mut i32) {
            *slot = 5;
            let mut g = Guard { slot };
            set(&mut g, Guard { slot: other });
        }",
        "pub fn caller<T>(x: &mut Cleanup<T>, y: Cleanup<T>) { set(x, y); }",
        "fn dispose<A>(x: A) { drop(Some(x)); }
         pub fn caller<T>(x: Cleanup<T>) { dispose(x); }",
        "fn a<A>(x: A, n: u32) { if n > 0 { b(x, n - 1) } }
         fn b<B>(x: B, n: u32) { a(x, n) }
         pub fn caller<T>(x: Cleanup<T>) { b(x, 1) }",
        "fn choose<A>(x: Option<A>, y: A) -> A { x.unwrap_or(y) }
         fn relay<B>(x: Option<B>, y: B) -> B { choose(x, y) }
         pub fn caller<T>(x: Option<Cleanup<T>>, y: Cleanup<T>) -> Cleanup<T> { relay(x, y) }",
    ] {
        project(body)
            .refresh()
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }

    // A borrow of a local still has the usual place restriction.
    for body in [
        "fn swap<A>(mut x: A, y: &mut A) { std::mem::swap(&mut x, y); drop(x); }
         pub fn caller<T>(x: Cleanup<T>, y: &mut Cleanup<T>) { swap(x, y); }",
        "fn turn<A>(mut x: A, r: &mut A) -> A { std::mem::swap(&mut x, r); x }
         fn take<B>(x: B, r: &mut B) { let z = turn(x, r); drop(z); }
         pub fn caller<T>(x: Cleanup<T>, r: &mut Cleanup<T>) { take(x, r); }",
    ] {
        let error = project(body).refresh().unwrap_err();
        assert!(
            error.contains("only reference-backed Rust places"),
            "{error}"
        );
    }
}

#[test]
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
            fn guarded::discard<T>(x: T) { requires Destruct::ready<T>(x); }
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
            fn guarded::discard<T>(x: T) { requires Destruct::ready<T>(x); ensures true; }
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
    // Moving the record supplies its own storage. Neither declaring the
    // borrowed slot as an extra input nor omitting it can authorize a
    // consuming call through a type parameter.
    let p = project("pub fn caller(slot: &mut i32) { discard(Guard { slot }); }");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    for (extra, expected) in [
        (
            "owns *self.slot;",
            "extra memory needs an explicit contract",
        ),
        ("", "missing resource fact `owns self.slot[0..1]`"),
    ] {
        let sidecar = format!(
            r#"{GUARD_DROP}
            impl Destruct for guarded::Guard {{
                fn drop_glue(self) {{ {extra} }}
            }}
            fn guarded::discard<T>(x: T) {{
                consumes T(x);
                requires Destruct::ready<T>(x);
            }}
            fn guarded::caller(slot: &mut i32) {{ ensures *slot == old(*slot); }}
        "#
        );
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .expect("ownership of a pointer cannot authorize a write through it");
        assert!(error.report().contains(expected), "{}", error.report());
    }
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
            requires Destruct::ready<B>(*slot);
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
#[test]
#[ignore = "nightly: live Charon extraction of contract-selected operations"]
fn charon_only_a_selected_operation_needs_a_consuming_contract() {
    let p = project(
        "fn pass<X>(value: X) -> X { value }
         pub fn caller<T>(v: Vec<Option<Cleanup<T>>>) -> Vec<Option<Cleanup<T>>> { pass(v) }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    // No Destruct implementation is needed to move the whole owner.
    let transfer = r#"verifying "borrow.rs";
        impl<T> Drop for guarded::Cleanup<T> {
            fn drop(&mut self) { ensures *self == old(*self); }
        }
        fn guarded::pass<X>(value: X) -> X { ensures result == value; }
        fn guarded::caller<T>(v: Vec<Option<guarded::Cleanup<T>>>) -> Vec<Option<guarded::Cleanup<T>>> {
            ensures result == v;
        }"#;
    ProgramVerificationSession::new_program_prepared(transfer, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    let restricted = transfer.replace(
        "ensures result == value;",
        "requires Destruct::ready<X>(value); ensures result == value;",
    );
    let error = ProgramVerificationSession::new_program_prepared(&restricted, &prepared)
        .err()
        .expect("a selected consuming operation needs a contract");
    assert!(
        error.report().contains("missing consuming Destruct"),
        "{}",
        error.report()
    );
}

#[test]
#[ignore = "nightly: conditional destruction through a library method"]
fn charon_fallback_checks_the_branch_that_discards_it() {
    let p = project(
        "pub enum Flag { Done, Pending }
         impl Drop for Flag { fn drop(&mut self) { if let Flag::Pending = self { panic!(); } } }
         fn alt<T>(x: Option<T>, y: T) -> T { x.unwrap_or(y) }
         pub fn caller(x: Option<Flag>, y: Flag) -> Flag { alt(x, y) }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let source = r#"verifying "borrow.rs";
        impl Drop for guarded::Flag {
            fn drop(&mut self) {
                requires *self == guarded::Flag::Done;
                ensures *self == old(*self);
            } by {
                match *self {
                    guarded::Flag::Done => { step_until(function.exit); },
                    guarded::Flag::Pending => { have false; step_until(function.exit); },
                }
            }
        }
        impl Destruct for guarded::Flag {
            fn drop_glue(self) {
                requires (self == guarded::Flag::Done);
                ensures true;
            } by { step_until(function.exit); }
        }
        fn guarded::alt<T>(x: Option<T>, y: T) -> T {
            requires x != Option<T>::None implies Destruct::ready<T>(y);
            ensures x == Option<T>::None implies result == y;
        }
        fn guarded::caller(x: Option<guarded::Flag>, y: guarded::Flag) -> guarded::Flag {
            requires x != Option<guarded::Flag>::None implies y == guarded::Flag::Done;
            ensures x == Option<guarded::Flag>::None implies result == y;
        }
    "#;
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    for (head, selected) in [
        ("fn guarded::alt<", "x != Option<T>::None"),
        ("fn guarded::caller(", "x != Option<guarded::Flag>::None"),
    ] {
        let wrong = source.replace(selected, &selected.replace("!=", "=="));
        let error = verify_rust_proof_after(&wrong, &prepared, head)
            .expect_err("the fallback is dropped on Some");
        assert!(
            error.report().contains("precondition clause"),
            "{}",
            error.report()
        );
    }
}

// The type parameters can denote the same type. The two branches
// consume different values, with a different precondition on each.
#[test]
#[ignore = "nightly: the selected destructor in Result::unwrap_or"]
fn charon_result_fallback_drops_the_error_or_the_default() {
    let p = project(
        "pub enum Flag { Pending, Done }
         impl Drop for Flag { fn drop(&mut self) {} }
         fn recover<T, E>(r: Result<T, E>, d: T) -> T { r.unwrap_or(d) }
         pub fn caller(x: Result<Flag, Flag>, y: Flag) -> Flag { recover(x, y) }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let source = r#"verifying "borrow.rs";
        impl Drop for guarded::Flag {
            fn drop(&mut self) { ensures *self == old(*self); }
        }
        impl Destruct for guarded::Flag {
            fn drop_glue(self) { requires self == guarded::Flag::Done; ensures true; }
        }
        fn guarded::recover<T, E>(r: Result<T, E>, d: T) -> T {
            requires (match r { Result::Ok(v) => true, Result::Err(e) => false }) implies Destruct::ready<T>(d);
            requires forall (error: E) { r == Result<T, E>::Err(error) implies Destruct::ready<E>(error) };
            ensures (match r { Result::Ok(v) => false, Result::Err(e) => true }) implies result == d;
        }
        fn guarded::caller(x: Result<guarded::Flag, guarded::Flag>, y: guarded::Flag) -> guarded::Flag {
            requires (match x { Result::Ok(v) => true, Result::Err(e) => false }) implies y == guarded::Flag::Done;
            requires forall (error: guarded::Flag) { x == Result<guarded::Flag, guarded::Flag>::Err(error) implies error == guarded::Flag::Done };
            ensures (match x { Result::Ok(v) => false, Result::Err(e) => true }) implies result == y;
        }
    "#;
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    for (head, condition) in [
        ("fn guarded::recover<", "Destruct::ready<T>(d)"),
        ("fn guarded::recover<", "Destruct::ready<E>(error)"),
        ("fn guarded::caller(", "y == guarded::Flag::Done"),
        ("fn guarded::caller(", "error == guarded::Flag::Done"),
    ] {
        let wrong = source.replace(condition, "true");
        let error = verify_rust_proof_after(&wrong, &prepared, head)
            .expect_err("each discarded value needs its own guard");
        assert!(
            error.report().contains("precondition clause"),
            "{condition}: {}",
            error.report()
        );
    }
}

#[test]
#[ignore = "nightly: operations available through receiver types"]
fn charon_contracts_can_select_methods_from_signatures_and_fields() {
    let p = project(
        "pub struct Log { pub entries: Vec<u32> }
         pub fn caller<T>(log: Log, v: Vec<T>) -> Vec<T> { discard(log); v }",
    );
    p.refresh().unwrap();
    let sidecar = r#"verifying "borrow.rs";
        fn guarded::discard<T>(x: T) { requires Destruct::ready<T>(x); }
        fn guarded::caller<T>(log: guarded::Log, v: Vec<T>) -> Vec<T> {
            consumes guarded::Log(log);
            requires Destruct::ready<Vec<T>>(v);
            ensures result == v;
        }
    "#;
    ProgramVerificationSession::new_program_prepared(sidecar, p.prepared().unwrap())
        .unwrap_or_else(|error| panic!("{}", error.report()));
}

#[test]
#[ignore = "nightly: consuming contracts at both lists of method arguments"]
fn charon_generic_method_selects_the_argument_destructor() {
    let contract = r#"verifying "borrow.rs";
        impl Drop for guarded::Flag {
            fn drop(&mut self) { ensures *self == old(*self); }
        }
        impl Destruct for guarded::Flag {
            fn drop_glue(self) { requires self == guarded::Flag::Done; ensures true; }
        }
        impl<A: Copy> guarded::Cell<A> {
            fn release<B>(&self, x: B) -> A {
                views *self;
                requires Destruct::ready<B>(x);
                ensures result == self.tag;
            }
        }
        fn guarded::caller(c: &guarded::Cell<u32>, x: guarded::Flag) -> u32 {
            views *c;
            requires x == guarded::Flag::Done;
            ensures result == c.tag;
        }
    "#;
    for action in ["", "Cell { tag: 5u32 }.release(Flag::Done);"] {
        let p = project(&format!(
            "pub struct Cell<A> {{ pub tag: A }}
             impl<A: Copy> Cell<A> {{
                 pub fn release<B>(&self, x: B) -> A {{ drop(x); self.tag }}
             }}
             pub enum Flag {{ Done, Pending }}
             impl Drop for Flag {{ fn drop(&mut self) {{ {action} }} }}
             pub fn caller(c: &Cell<u32>, x: Flag) -> u32 {{ c.release(x) }}"
        ));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        if action.is_empty() {
            ProgramVerificationSession::new_program_prepared(contract, &prepared)
                .unwrap_or_else(|error| panic!("{}", error.report()));
            let wrong = contract.replace("requires x == guarded::Flag::Done;", "");
            let error = verify_rust_proof_after(&wrong, &prepared, "fn guarded::caller(")
                .expect_err("the receiver is Copy but the argument has a guarded destructor");
            assert!(
                error.report().contains("precondition clause"),
                "{}",
                error.report()
            );
        } else {
            // Even an unconditional specialization must retain the call
            // edge from the method instance to the argument's destructor.
            let plain = contract.replace("requires self == guarded::Flag::Done;", "");
            let error = ProgramVerificationSession::new_program_prepared(&plain, &prepared)
                .err()
                .expect("release calls the same destructor again");
            let report = error.report();
            let report = click::languages::rust::names::display_rust_names(&report);
            assert!(
                report.contains("could not certify termination") && report.contains("release"),
                "{report}"
            );
        }
    }
}

#[test]
#[ignore = "nightly: consuming contracts at types without a resource"]
fn charon_specialization_can_erase_ownership_but_keep_a_value_guard() {
    let p = project(
        "pub enum Flag { Done, Pending }
         impl Drop for Flag { fn drop(&mut self) {} }
         pub enum Choice<A> { Left(A), Empty }
         pub fn caller(r: Wrap<Flag>, e: Choice<Flag>, v: &Vec<Flag>) -> usize {
             discard(r);
             discard(e);
             discard(1u32);
             let _it = v.iter();
             v.len()
         }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let contract = r#"verifying "borrow.rs";
        impl Drop for guarded::Flag {
            fn drop(&mut self) { ensures *self == old(*self); }
        }
        impl Destruct for guarded::Flag {
            fn drop_glue(self) { requires self == guarded::Flag::Done; ensures true; }
        }
        fn guarded::discard<T>(x: T) {
            consumes T(x);
            requires Destruct::ready<T>(x);
        }
        fn guarded::caller(r: guarded::Wrap<guarded::Flag>,
                           e: guarded::Choice<guarded::Flag>, v: &Vec<guarded::Flag>) -> usize {
            requires r.value == guarded::Flag::Done;
            requires Destruct::ready<guarded::Choice<guarded::Flag>>(e);
            ensures result == v.len();
        }
    "#;
    for owner in ["consumes T(x);", ""] {
        let source = contract.replace("consumes T(x);", owner);
        ProgramVerificationSession::new_program_prepared(&source, &prepared)
            .unwrap_or_else(|error| panic!("{}", error.report()));
    }
    for condition in [
        "requires r.value == guarded::Flag::Done;",
        "requires Destruct::ready<guarded::Choice<guarded::Flag>>(e);",
    ] {
        let wrong = contract.replace(condition, "");
        let error = verify_rust_proof_after(&wrong, &prepared, "fn guarded::caller(")
            .expect_err("consuming no memory still requires the destructor's precondition");
        assert!(
            error.report().contains("precondition clause"),
            "{}",
            error.report()
        );
    }
    let empty = contract.replace("ensures true;", "");
    let error = ProgramVerificationSession::new_program_prepared(&empty, &prepared)
        .err()
        .expect("a written contract still needs a claim");
    assert!(
        error.report().contains("must contain at least one"),
        "{}",
        error.report()
    );
}

// A struct drops what an enum field holds. Its owner cannot keep the box or
// the vector, and the cleanup takes the enum's resource.
#[test]
fn charon_a_struct_drops_what_its_enum_field_holds() {
    const SOURCE: &str = "\
pub enum E { A(u32), B(Box<u32>) }
pub struct Inner { pub c: Option<Box<u32>> }
pub enum Nested { A(u32), B(Inner) }
pub enum Holder<T> { A(u32), B(T) }
pub struct Boxed { pub e: E }
pub struct Deep { pub e: Option<Nested> }
pub struct Row { pub e: Holder<Vec<u32>> }
pub struct Wrap<T> { pub e: Option<T> }
pub struct Part<T> { pub e: Holder<T> }
pub struct Plain { pub e: Holder<u32>, pub o: Option<u32> }
pub fn boxed(v: Box<u32>) { let _w = Boxed { e: E::B(v) }; }
pub fn deep(v: Box<u32>) { let _w = Deep { e: Some(Nested::B(Inner { c: Some(v) })) }; }
pub fn row(v: Vec<u32>) { let _w = Row { e: Holder::B(v) }; }
pub fn wrap<T>(v: T) { let _w = Wrap { e: Some(v) }; }
pub fn part<T>(v: T) { let _w = Part { e: Holder::B(v) }; }
pub fn plain(v: u32) -> u32 { let _w = Plain { e: Holder::B(v), o: Some(v) }; v }
";
    // Each level of the field's enum is one match of the generated cleanup.
    const DEEP_GLUE: &str = "\
by { step(); step(); step(); step(); step(); step(); step();
  match region(6).result {
    Option::None => { step_until(function.exit); close(); }
    Option::Some(n) => {
      unfold(Option<m::Nested>(self.e));
      match n {
        m::Nested::A(k) => { step_until(function.exit); close(); }
        m::Nested::B(i) => { match i { m::Inner::Inner(c) => {
          unfold(m::Nested(n));
          match c {
            Option::None => { unfold(Option<Box<u32>>(c)); step_until(function.exit); close(); }
            Option::Some(b) => { unfold(Option<Box<u32>>(c)); step_until(function.exit); close(); }
          } } } }
      } } } }";
    let p = Project::isolated("");
    fs::create_dir(p.root.join("src")).unwrap();
    fs::write(p.root.join("src/lib.rs"), SOURCE).unwrap();
    let functions = ["boxed", "deep", "row", "wrap", "part", "plain"];
    fs::write(
        p.config(),
        serde_json::to_vec(&serde_json::json!({
            "schema":4,"language":"rust","target":"x86_64-unknown-linux-gnu",
            "source":"src/lib.rs","exporter":std::env::var("CLICK_CHARON").unwrap(),
            "artifact":"crate.ullbc",
            "crate":{"name":"m","edition":"2021","features":[],
                "roots":functions.map(|f| format!("m::{f}")),"files":["src/lib.rs"]}
        }))
        .unwrap(),
    )
    .unwrap();
    p.adopt_config();
    p.refresh().unwrap();
    let generic = [
        ("wrap", "Option<T>(Option::Some(v))"),
        ("part", "m::Holder<T>(m::Holder::B(v))"),
    ];
    let verify = |body: &str| {
        let mut sidecar = format!("import click::rust::vec;\nverifying \"src/lib.rs\";\n{body}");
        // An abstract drop needs its function's contract to load.
        for (name, held) in generic {
            if !body.contains(&format!("fn m::{name}<T>")) {
                sidecar.push_str(&format!(
                    "\nfn m::{name}<T>(v: T) {{ requires Destruct::ready<T>(v); consumes T(v); \
                     ensures 0 == 0; }} by {{ fold({held}); step_until(function.exit); close(); }}"
                ));
            }
        }
        ProgramVerificationSession::new_program_prepared(&sidecar, p.prepared().unwrap())
            .map(|_| ())
            .map_err(|error| error.report())
    };
    let glue = |record: &str, held: &str, proof: &str| {
        format!(
            "impl Destruct for m::{record} {{ fn drop_glue(&mut self) {{\
             owns *self; consumes {held}(self.e); ensures 0 == 0; }} {proof} }}\n"
        )
    };
    let deep_held = "Option<m::Nested>";
    for (signature, held, glue, folds) in [
        (
            "boxed(v: Box<u32>)",
            "Box<u32>",
            glue("Boxed", "m::E", ""),
            "fold(m::E(m::E::B(v)));".to_string(),
        ),
        (
            "deep(v: Box<u32>)",
            "Box<u32>",
            glue("Deep", deep_held, DEEP_GLUE),
            format!(
                "fold(Option<Box<u32>>(Option::Some(v)));\
                 fold(m::Nested(m::Nested::B(m::Inner::Inner(Option::Some(v)))));\
                 fold({deep_held}({deep_held}::Some(m::Nested::B(m::Inner::Inner(Option::Some(v))))));"
            ),
        ),
        (
            "row(v: Vec<u32>)",
            "Vec<u32>",
            String::new(),
            "fold(m::Holder<Vec<u32>>(m::Holder::B(v)));".into(),
        ),
        (
            "wrap<T>(v: T)",
            "T",
            String::new(),
            "fold(Option<T>(Option::Some(v)));".into(),
        ),
        (
            "part<T>(v: T)",
            "T",
            String::new(),
            "fold(m::Holder<T>(m::Holder::B(v)));".into(),
        ),
    ] {
        let ready = if held == "T" {
            "requires Destruct::ready<T>(v); "
        } else {
            ""
        };
        let contract = |clause: &str, proof: &str| {
            format!(
                "{glue}fn m::{signature} {{ {ready}{clause} {held}(v); ensures 0 == 0; }}{proof}"
            )
        };
        let proof = format!(" by {{ {folds} step_until(function.exit); close(); }}");
        verify(&contract("consumes", &proof))
            .unwrap_or_else(|error| panic!("{signature}: {error}"));
        let error = verify(&contract("owns", &proof)).unwrap_err();
        assert!(
            error.contains("missing resource fact"),
            "{signature}: {error}"
        );
    }
    // Without a stated cleanup the refusal names the contract to write.
    let error =
        verify("fn m::boxed(v: Box<u32>) { owns Box<u32>(v); ensures 0 == 0; }").unwrap_err();
    assert!(
        error.contains("Boxed as Destruct>::drop_glue`: the sidecar states no contract for it"),
        "{error}"
    );
    // A cleanup that claims to free nothing is itself refused.
    verify(
        "impl Destruct for m::Boxed { fn drop_glue(&mut self) { owns *self; ensures 0 == 0; } }",
    )
    .unwrap_err();
    // An enum of scalars needs no cleanup.
    verify("fn m::plain(v: u32) -> u32 { ensures result == v; }").unwrap();
}
