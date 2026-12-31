use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/generic-traits/shapes.click");

// A generic crate trait's block states every instance's interface with its
// type parameter abstract; an instance's own block adds clauses at its
// type. Each implementation refines its instance's interface, and a call
// through a bound or `dyn` of an instance assumes it.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.4s in the parallel gate"]
fn charon_generic_trait_instances_refine_their_interfaces() {
    let p = Project::from_fixture("design/charon-trial/generic-traits");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        // The generic block binds every instance's implementation.
        (
            "        ensures result != x;\n    }\n}\n\n// The `i32`",
            "        ensures result != x;\n        ensures result == x;\n    }\n}\n\n// The `i32`",
            "the trait method interface `generic_traits::Scale<u32>::scale`",
        ),
        // It is checked once for every type: a value of an abstract type has
        // equality only, so arithmetic belongs in an instance's block.
        (
            "        ensures result != x;\n    }\n}\n\n// The `i32`",
            "        ensures result != x;\n        ensures result == x + 1;\n    }\n}\n\n// The `i32`",
            "the generic interface `generic_traits::Scale<T>::scale` does not mean something at every type",
        ),
        // The instance block binds only its instance's.
        (
            "        ensures x < result;\n    }\n}\n\ntrait generic_traits::Scale<u32>",
            "        ensures x + 1 < result;\n    }\n}\n\ntrait generic_traits::Scale<u32>",
            "(in <generic_traits::Square as generic_traits::Scale<i32>>::scale)`",
        ),
        // A call through the `u32` instance knows the generic clauses and its
        // own, not the `i32` instance's.
        (
            "    requires x <= 1000;\n    ensures result != x;\n}\n\nfn generic_traits::through_bound",
            "    requires x <= 1000;\n    ensures x < result;\n}\n\nfn generic_traits::through_bound",
            "(in generic_traits::wide_total)`",
        ),
    ] {
        assert!(SIDECAR.contains(before), "{before}");
        let invalid = SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the interfaces do not justify must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

const OBJECT_SIDECAR: &str =
    include_str!("../../design/charon-trial/generic-trait-objects/shapes.click");

// A generic crate trait's `function`s are each instance's object fields at
// the instance's types, `last(self) -> T` an `i32` field of `Bag<i32>`'s
// object and `items(self) -> List<T>` a `List<i32>` one. A struct packed as
// an instance's object has its implementation's definitions as the fields.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5s in the parallel gate"]
fn charon_generic_trait_objects_carry_state_at_each_instance() {
    let p = Project::from_fixture("design/charon-trial/generic-trait-objects");
    fs::write(p.root.join("borrow.click"), OBJECT_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(OBJECT_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // Keep the original full positive check. Select complete function
    // proofs for local failures; declaration/interface boundary cases
    // retain their original whole-module checks.
    for (head, before, after, expected) in [
        // The generic interface binds the implementation's memory.
        (
            Some("fn insert(&mut self, x: i32)"),
            "        ensures count(self) == old(count(self)) + 1;",
            "        ensures count(self) == old(count(self)) + 2;",
            "(in <bags::Counter as bags::Bag<i32>>::insert)`",
        ),
        // A call through the instance knows the interface's fields only.
        (
            Some("fn bags::fill<"),
            "    ensures result == old(count(bag)) + 1;\n    ensures last(bag) == x;\n}\n\nfn bags::fill_dyn",
            "    ensures result == old(count(bag)) + 1;\n    ensures last(bag) == x + 1;\n}\n\nfn bags::fill_dyn",
            "(in bags::fill)`",
        ),
        // The packed struct's fields follow its definitions.
        (
            Some("fn bags::through_dyn("),
            "fn bags::through_dyn(x: i32) -> i32 {\n    ensures result == x;",
            "fn bags::through_dyn(x: i32) -> i32 {\n    ensures result == x + 1;",
            "(in bags::through_dyn)`",
        ),
        // An implementation defines a `List<T>` field at its instance.
        (
            Some("fn put(&mut self, x: i32)"),
            "        List<i32>::Cons(self.value, List<i32>::Nil)",
            "        List<i32>::Nil",
            "(in <bags::Slot as bags::Holder<i32>>::put)`",
        ),
    ] {
        assert!(OBJECT_SIDECAR.contains(before), "{before}");
        let invalid = OBJECT_SIDECAR.replacen(before, after, 1);
        let error = if let Some(head) = head {
            verify_rust_proof_after(&invalid, &prepared, head)
                .expect_err("a claim the object state does not justify must fail")
        } else {
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
                .err()
                .expect("a claim the object state does not justify must fail")
        };
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

const STATE_SIDECAR: &str = include_str!("../../design/charon-trial/generic-state/holders.click");

// A generic trait's object resource takes the trait's type parameters,
// `Holder::object<T>`, so `impl<T: Copy> Holder<T> for Wrap<T>` is verified
// once with `T` abstract and refines the generic block's interface. A caller
// packs a `Wrap<u32>` into the instance's object, `Holder::object<u32>`, with
// the definitions read at `u32`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.8s in the parallel gate"]
fn charon_generic_object_state_is_verified_once_for_every_type() {
    let p = Project::from_fixture("design/charon-trial/generic-state");
    fs::write(p.root.join("borrow.click"), STATE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(STATE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (head, before, after, expected) in [
        // The generic implementation answers to the generic interface.
        (
            "{\n    }\n    fn get(&self) -> T ",
            "        ensures result == held(self);\n    }\n}",
            "        ensures result != held(self);\n    }\n}",
            "(in <generic_state::Wrap<T> as generic_state::Holder<T>>::get)`",
        ),
        // A caller knows the packed struct's fields from the definitions.
        (
            "fn generic_state::through_dyn(",
            "fn generic_state::through_dyn(x: u32) -> u32 {\n    ensures result == x;",
            "fn generic_state::through_dyn(x: u32) -> u32 {\n    ensures result == x + 1;",
            "(in generic_state::through_dyn)`",
        ),
        // A shared reference keeps the fields the definitions do not read.
        (
            "fn generic_state::through_peek(",
            "    ensures result == 7;",
            "    ensures result == 8;",
            "(in generic_state::through_peek)`",
        ),
    ] {
        assert!(STATE_SIDECAR.contains(before), "{before}");
        let invalid = STATE_SIDECAR.replacen(before, after, 1);
        let error = verify_rust_proof_after(&invalid, &prepared, head)
            .expect_err("a claim the object state does not justify must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
    // An implementation for every type whose `requires` the interface does
    // not give is refused, as an instance's is.
    let invalid = STATE_SIDECAR.replacen(
        "    fn put(&mut self, x: T) {\n    }\n    fn get",
        "    fn put(&mut self, x: T) {\n        requires self.puts == 7;\n    }\n    fn get",
        1,
    );
    assert_ne!(invalid, STATE_SIDECAR);
    let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("a narrower generic implementation must be refused");
    let rendered = format!("{error}");
    let rendered = click::languages::rust::names::display_rust_names(&rendered);
    assert!(
        rendered.contains(
            "`<generic_state::Wrap<T> as generic_state::Holder<T>>::put` does not refine the \
             trait method interface `generic_state::Holder<T>::put`"
        ),
        "{rendered}"
    );
}

const IMPL_SIDECAR: &str = include_str!("../../design/charon-trial/generic-impls/shapes.click");

// A generic implementation, `impl<T> Keep<T> for Echo`, and a generic
// function, `pick<U: Copy>`, are each verified once with an abstract
// type. A call at a scalar type calls that instance, whose contract is the
// generic one at its types.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.8s in the parallel gate"]
fn charon_generic_implementations_are_verified_once_for_every_type() {
    let p = Project::from_fixture("design/charon-trial/generic-impls");
    fs::write(p.root.join("borrow.click"), IMPL_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(IMPL_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        // The generic implementation answers to the generic interface.
        (
            "        ensures result == x;\n    }\n}\n\n// One",
            "        ensures result != x;\n    }\n}\n\n// One",
            "(in <generic_impls::Echo as generic_impls::Keep<T>>::keep)`",
        ),
        // The generic function's body is checked once for every type.
        (
            "    ensures not first implies result == b;",
            "    ensures result == a;",
            "(in generic_impls::pick)`",
        ),
        // A caller at `u32` knows the instance's contract and no more.
        (
            "fn generic_impls::through_wide(x: u32) -> u32 {\n    ensures result == x;",
            "fn generic_impls::through_wide(x: u32) -> u32 {\n    ensures result == x + 1;",
            "(in generic_impls::through_wide)`",
        ),
        (
            "    ensures result == y;",
            "    ensures result == x;",
            "(in generic_impls::choose)`",
        ),
    ] {
        assert!(IMPL_SIDECAR.contains(before), "{before}");
        let invalid = IMPL_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the generic contracts do not justify must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

// A call through `Keep<i32>` may run a generic implementation, so the
// implementation answers to that instance's own block too, whether or not a
// call names the implementation at `i32`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: a live capture and twelve crate checks"]
fn charon_generic_implementations_refine_each_instance_block() {
    let p = Project::isolated("");
    let source = r#"
        pub trait Keep<T> { fn keep(&self, x: T) -> T; }
        pub struct Echo;
        impl<T> Keep<T> for Echo { fn keep(&self, x: T) -> T { x } }
        pub fn bound<K: Keep<i32>>(k: &K, x: i32) -> i32 { k.keep(x) }
        pub fn object(k: &dyn Keep<i32>, x: i32) -> i32 { k.keep(x) }
        pub fn through_bound() -> i32 { let e = Echo; bound(&e, 3) }
        pub fn through_object() -> i32 { let e = Echo; object(&e, 3) }

        pub trait Pick<A, B> { fn pick(&self, a: A, b: B) -> A; }
        pub struct Left;
        impl<T> Pick<T, i32> for Left { fn pick(&self, a: T, _b: i32) -> T { a } }
        pub fn left(p: &dyn Pick<u8, i32>, a: u8) -> u8 { p.pick(a, 1) }
        pub fn through_left() -> u8 { let l = Left; left(&l, 3) }
        pub fn other(p: &dyn Pick<i32, u8>, a: i32) -> i32 { p.pick(a, 1) }

        pub trait Holder<V> { fn put(&mut self, x: V); fn get(&self) -> V; }
        pub struct Wrap<V> { pub value: V, pub puts: u32 }
        impl<V: Copy> Holder<V> for Wrap<V> {
            fn put(&mut self, x: V) { self.value = x; }
            fn get(&self) -> V { self.value }
        }
        pub fn store(h: &mut dyn Holder<u32>, x: u32) -> u32 { h.put(x); h.get() }
        pub fn through_store() -> u32 {
            let mut w = Wrap { value: 0, puts: 7 };
            store(&mut w, 3)
        }
        pub fn direct() -> u32 {
            let mut w = Wrap { value: 0u32, puts: 7 };
            w.put(3);
            w.get()
        }
    "#;
    fs::write(p.root.join("lib.rs"), source).unwrap();
    let roots = [
        "through_bound",
        "through_object",
        "through_left",
        "other",
        "through_store",
        "direct",
    ]
    .map(|root| format!("demo::{root}"));
    fs::write(
        p.config(),
        serde_json::to_vec(&serde_json::json!({
            "schema": 4, "language": "rust", "target": "x86_64-unknown-linux-gnu",
            "source": "lib.rs", "exporter": std::env::var("CLICK_CHARON").unwrap(),
            "artifact": "crate.ullbc",
            "crate": {
                "name": "demo", "edition": "2021", "features": [], "roots": roots,
                "files": ["lib.rs"],
            },
        }))
        .unwrap(),
    )
    .unwrap();
    p.adopt_config();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = r#"verifying "lib.rs";
trait demo::Keep<T> { fn keep(&self, x: T) -> T { ensures result == x; } }
trait demo::Keep<i32> { fn keep(&self, x: i32) -> i32 { requires x <= 9; ensures result == x and result <= x; ensures result <= 9; } }
impl<T> demo::Keep<T> for demo::Echo { fn keep(&self, x: T) -> T { ensures result == x; } }
fn demo::bound<K: demo::Keep<i32>>(k: &K, x: i32) -> i32 { requires x <= 9; ensures result <= 9; }
fn demo::object(k: &dyn demo::Keep<i32>, x: i32) -> i32 { requires x <= 9; ensures result <= 9; }
fn demo::through_bound() -> i32 { ensures result <= 9; }
fn demo::through_object() -> i32 { ensures result <= 9; }

trait demo::Pick<A, B> { fn pick(&self, a: A, b: B) -> A { ensures true; } }
trait demo::Pick<u8, i32> { fn pick(&self, a: u8, b: i32) -> u8 { ensures result == a; } }
trait demo::Pick<i32, u8> { fn pick(&self, a: i32, b: u8) -> i32 { ensures result == 5; } }
impl<T> demo::Pick<T, i32> for demo::Left { fn pick(&self, a: T, _b: i32) -> T { ensures result == a; } }
fn demo::left(p: &dyn demo::Pick<u8, i32>, a: u8) -> u8 { ensures result == a; }
fn demo::through_left() -> u8 { ensures result == 3; }
fn demo::other(p: &dyn demo::Pick<i32, u8>, a: i32) -> i32 { ensures result == 5; }

trait demo::Holder<V> {
    function held(self) -> V;
    fn put(&mut self, x: V) { ensures held(self) == x; }
    fn get(&self) -> V { ensures result == held(self); }
}
trait demo::Holder<u32> { fn put(&mut self, x: u32) { requires x <= 9; ensures held(self) <= 9; } }
impl<V: Copy> demo::Holder<V> for demo::Wrap<V> {
    function held(self) -> V { self.value }
    fn put(&mut self, x: V) { }
    fn get(&self) -> V { }
}
fn demo::store(h: &mut dyn demo::Holder<u32>, x: u32) -> u32 { requires x <= 9; ensures result == x; }
fn demo::through_store() -> u32 { ensures result == 3; }
fn demo::direct() -> u32 { ensures result == 3; }
"#;
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let generic_block =
        "trait demo::Keep<T> { fn keep(&self, x: T) -> T { ensures result == x; } }\n";
    let keep = "`<demo::Echo as demo::Keep<i32>>::keep` does not refine the trait method \
                interface `demo::Keep<i32>::keep`";
    for (changes, expected) in [
        // No implementation returns 5 for 3.
        (
            vec![("ensures result <= 9; } }", "ensures result == 5; } }")],
            keep,
        ),
        // Its clauses hold where its own `requires` does, and no further.
        (
            vec![(
                "requires x <= 9; ensures result == x and result <= x; ensures result <= 9; } }",
                "ensures result <= 9; } }",
            )],
            keep,
        ),
        // An instance block needs no generic block to bind its callers.
        (
            vec![
                (generic_block, ""),
                ("ensures result <= 9; } }", "ensures result == 5; } }"),
            ],
            keep,
        ),
        // The implementation covers the instances its fixed argument matches.
        (
            vec![(
                "b: i32) -> u8 { ensures result == a;",
                "b: i32) -> u8 { ensures result == 5;",
            )],
            "`<demo::Left as demo::Pick<u8, i32>>::pick` does not refine the trait method \
             interface `demo::Pick<u8, i32>::pick`",
        ),
        // An object's state is read by the implementation's definitions.
        (
            vec![("ensures held(self) <= 9;", "ensures held(self) == 5;")],
            "`<demo::Wrap<u32> as demo::Holder<u32>>::put` does not refine the trait method \
             interface `demo::Holder<u32>::put`",
        ),
    ] {
        let mut invalid = sidecar.to_string();
        for (before, after) in changes {
            assert!(invalid.contains(before), "{before}");
            invalid = invalid.replacen(before, after, 1);
        }
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("an instance's promise the generic implementation does not keep must fail");
        let rendered = format!("{error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

const STRUCT_SIDECAR: &str = include_str!("../../design/charon-trial/generic-structs/cells.click");

// A generic struct's fields of `T` are values of `T` in memory: generic
// functions over `&Cell<T>` and `&mut Pair<T>`, and the struct's own
// methods, are verified once with `T` abstract, and calls at `i32`, `u8` and
// `u32` use their contracts at the instances' own layouts.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.9s in the parallel gate"]
fn charon_generic_struct_fields_are_verified_once_for_every_type() {
    let p = Project::from_fixture("design/charon-trial/generic-structs");
    fs::write(p.root.join("borrow.click"), STRUCT_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(STRUCT_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // At x = 1 the method caller returns 1, so claiming zero is false.
    // Check the same concrete setup with its valid postcondition first.
    let method_contract =
        "fn generic_structs::via_methods(x: u32) -> u32 {\n    ensures result == x;";
    let witness_contract = "fn generic_structs::via_methods(x: u32) -> u32 {\n    requires x == 1u32;\n    ensures result == 1u32;";
    assert!(STRUCT_SIDECAR.contains(method_contract));
    let witness = STRUCT_SIDECAR.replacen(method_contract, witness_contract, 1);
    verify_rust_function(&witness, &prepared, "generic_structs::via_methods")
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (head, before, after, expected) in [
        // Two fields of `T` are two values.
        (
            "fn generic_structs::swap<",
            "    ensures pair.first == old(pair.second);",
            "    ensures pair.first == old(pair.first);",
            "(in generic_structs::swap)`",
        ),
        // A caller at `u8` knows the instance's contract and no more.
        (
            "fn generic_structs::swapped(",
            "    ensures result == y;",
            "    ensures result == x;",
            "(in generic_structs::swapped)`",
        ),
        // A stored value of `T` reads back as itself, and only as itself:
        // a generic struct's method is verified once.
        (
            "fn get(",
            "        ensures result == self.value;",
            "        ensures result != self.value;",
            "(in generic_structs::Cell<T>::get)`",
        ),
        // Generic code's calls of generic code at its own `U` have their
        // contracts at `U`.
        (
            "fn generic_structs::read_twice<",
            "        ensures result == self.value;\n    }\n\n    fn set",
            "        ensures true;\n    }\n\n    fn set",
            "(in generic_structs::read_twice)`",
        ),
        (
            "fn generic_structs::via_methods(",
            "fn generic_structs::via_methods(x: u32) -> u32 {\n    ensures result == x;",
            "fn generic_structs::via_methods(x: u32) -> u32 {\n    requires x == 1u32;\n    ensures result == 0u32;",
            "(in generic_structs::via_methods)`",
        ),
    ] {
        assert!(STRUCT_SIDECAR.contains(before), "{before}");
        let invalid = STRUCT_SIDECAR.replacen(before, after, 1);
        // Recheck the affected method or caller, including its dependencies.
        // The positive run above still covers the entire fixture.
        let error = verify_rust_proof_after(&invalid, &prepared, head)
            .expect_err("a claim the generic contracts do not justify must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

const REFERENCE_SIDECAR: &str = include_str!("../../design/charon-trial/generic-refs/refs.click");

// A reference to a value of `T`, `&T` or `&mut T`, reads and writes one value
// of `T` in memory: generic functions over them are verified once, and calls
// at `u32` pass references to struct fields.
#[test]
fn charon_references_to_type_parameter_values_are_verified_once() {
    let p = Project::from_fixture("design/charon-trial/generic-refs");
    fs::write(p.root.join("borrow.click"), REFERENCE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(REFERENCE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        // Two references to `T` are two places.
        (
            "    ensures *left == old(*right);",
            "    ensures *left == old(*left);",
            // Named by the edited clause's position, computed below.
            "",
        ),
        // A caller at `u32` owns what it lends as `&mut u32`.
        (
            "    owns slots.a;\n    owns slots.b;\n    ensures result",
            "    owns slots.a;\n    views slots.b;\n    ensures result",
            "generic_refs::use_refs",
        ),
    ] {
        assert!(REFERENCE_SIDECAR.contains(before), "{before}");
        let invalid = REFERENCE_SIDECAR.replacen(before, after, 1);
        let expected = if expected.is_empty() {
            let clause = invalid.find(after).unwrap() + after.find("ensures").unwrap();
            let line = invalid[..clause].matches('\n').count() + 1;
            let column = clause
                - invalid[..clause]
                    .rfind('\n')
                    .map_or(0, |newline| newline + 1)
                + 1;
            format!("`{line}:{column} (in generic_refs::exchange)`")
        } else {
            expected.to_string()
        };
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the generic contracts do not justify must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

// `slot[0..sizeof(T)]` read as bytes at `T` is four `u32`s at the caller, whose
// `slots.b` starts one `u32` after the `slots.a` it gave away.
#[test]
fn charon_a_generic_range_does_not_grow_at_an_instance() {
    let p = Project::from_fixture("design/charon-trial/generic-refs");
    fs::write(p.root.join("borrow.click"), REFERENCE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    let put = "slot: &mut T, value: T) {\n    owns *slot;";
    assert!(REFERENCE_SIDECAR.contains(put));
    for range in [
        "slot[0..sizeof(T)]",
        "slot[0u64..sizeof(T)]",
        "uninitialized(slot[0u64..sizeof(T)])",
    ] {
        let widened =
            format!("slot: &mut T, value: T) {{\n    consumes *slot;\n    produces {range};");
        let error = ProgramVerificationSession::new_program_prepared(
            &REFERENCE_SIDECAR.replacen(put, &widened, 1),
            &prepared,
        )
        .err()
        .unwrap_or_else(|| panic!("accepted `{range}`"));
        let rendered = format!("{error:?} {error}");
        assert!(
            rendered.contains("counts bytes, but its base does not point to bytes"),
            "{rendered}"
        );
    }
}

// A store of a `T` writes all of its bytes. Taking it for eight bytes proved
// that a wider value keeps its ninth.
#[test]
fn charon_a_store_through_a_type_parameter_reference_writes_the_whole_value() {
    let p = Project::from_fixture("design/charon-trial/generic-refs");
    let kept = "    ensures (slot as (uint8 *))[8] == old((slot as (uint8 *))[8]);\n";
    let sidecar = format!(
        "verifying \"refs.rs\";\nfn generic_refs::put<T: Copy>(slot: &mut T, value: T) {{\n    \
         owns *slot;\n    requires 8u64 < sizeof(T);\n    ensures *slot == value;\n{kept}}}\n"
    );
    let valid = sidecar.replace(kept, "");
    fs::write(p.root.join("borrow.click"), &valid).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&valid, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
        .err()
        .expect("the store may change the ninth byte");
    let rendered = format!("{error:?} {error}");
    let expected = claims::named_in_failure(&sidecar, &prepared, kept.trim());
    assert!(rendered.contains(&expected), "{rendered}");
}

// A value of a `Copy` parameter owns nothing, so `produces T(x)` is free in
// the body and gives a caller at `Box<u32>` a box nothing holds. The bound is
// the source's to give: a head writes `Copy` only where the source does.
#[test]
fn charon_a_copy_bound_the_source_lacks_is_refused() {
    let refused = |fixture: &str, sidecar: &str, function: &str| {
        let p = Project::from_fixture(fixture);
        fs::write(p.root.join("borrow.click"), sidecar).unwrap();
        let error =
            ProgramVerificationSession::new_program_prepared(sidecar, p.prepared().unwrap())
                .err()
                .unwrap_or_else(|| panic!("accepted:\n{sidecar}"));
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = format!("`T: Copy` is not a bound of `{function}` in the Rust source");
        assert!(rendered.contains(&expected), "{rendered}");
    };
    for head in [
        "fn owned_generics::discard<T: Copy>",
        "fn owned_generics::discard<T: Clone + Copy>",
        "extern fn owned_generics::discard<T: Copy>",
    ] {
        refused(
            "design/charon-trial/owned-generics",
            &format!("verifying \"owned.rs\";\n{head}(x: T) {{\n    produces T(x);\n}}\n"),
            "owned_generics::discard",
        );
    }
    refused(
        "design/charon-trial/generic-stack",
        "verifying \"stack.rs\";\nimpl<T: Copy> generic_stack::Stack<T> {\n    \
         fn size(&self) -> usize {\n        ensures result == self.len;\n    }\n}\n",
        "generic_stack::Stack<T>::size",
    );
}

// Both native use_refs bodies retain the original two field-reference calls.
// This is a search refusal, so bound deterministic work rather than wall time.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: true and false claims after field-reference calls"]
fn rust_field_reference_false_postconditions_fail_promptly() {
    for (directory, sidecar, owner) in [
        (
            "design/charon-trial/generic-refs",
            REFERENCE_SIDECAR,
            "generic_refs::use_refs",
        ),
        (
            "tests/fixtures/rust-verification/field-reference-calls",
            include_str!("../fixtures/rust-verification/field-reference-calls/refs.click"),
            "nongeneric_refs::use_refs",
        ),
    ] {
        let project = Project::from_fixture(directory);
        fs::write(project.root.join("borrow.click"), sidecar).unwrap();
        let prepared = project.prepared().unwrap();
        ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
        let invalid = sidecar.replace(
            "ensures result == old(slots.a);",
            "ensures result == old(slots.b);",
        );
        assert_ne!(invalid, sidecar);
        let (result, work) = click::instrumentation::measure_deterministic_work(|| {
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        });
        let error = result
            .err()
            .expect("the swapped field is not the returned value");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected =
            claims::named_in_failure(&invalid, &prepared, "ensures result == old(slots.b);");
        assert!(rendered.contains(&expected), "{rendered}");
        assert!(work < 1_000_000, "{owner}: refusal took {work} work");
    }
}

const RESOURCE_SIDECAR: &str =
    include_str!("../../design/charon-trial/generic-resources/cells.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn charon_generic_resource_fields_retain_their_entry_names() {
    let records = check_rust_round_trip("design/charon-trial/generic-resources", "cells.click");
    // Unfolding consumes the resource. Its abstract value still has an
    // entry name, even when the program type of the field is a parameter.
    assert!(
        records
            .lines()
            .any(|row| { row.split('\t').nth(6) == Some("cell->value == old(before.value)") })
    );
}

// A generic resource, `cell<T>`, is written out at its own parameter, which
// checks the generic functions' proofs once for every `T`, and at each type
// a use names: `set_and_get` calls the instances at `u32` and holds the
// instance each call produces under its own `after`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.6s in the parallel gate"]
fn charon_generic_resources_are_checked_once_and_used_at_each_type() {
    let p = Project::from_fixture("design/charon-trial/generic-resources");
    fs::write(p.root.join("borrow.click"), RESOURCE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(RESOURCE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // The Rust argument is u32. Its logical method is selected at
    // uint32, while the source function still verifies at its own type.
    let labeled = RESOURCE_SIDECAR
        .replace(
            "resource cell<T: Copy>",
            "bound Label<T> { function value(x: T) -> T; }
            function identify(x: uint32) -> uint32 { x }
            instance Label<uint32> { function value = identify; }
            resource tag<T: Label>(x: T) { fact Label::value<T>(x) == x; }
            resource cell<T: Copy>",
        )
        .replace(
            "ensures result == x;",
            "views tag<u32>(x); ensures result == x;",
        );
    ProgramVerificationSession::new_program_prepared(&labeled, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let missing = labeled.replace("instance Label<uint32> { function value = identify; }", "");
    let error = ProgramVerificationSession::new_program_prepared(&missing, &prepared)
        .err()
        .expect("the concrete Rust argument needs a Label instance");
    assert!(
        error.message().contains("no instance of `Label`"),
        "{error}"
    );
    for (before, after, expected) in [
        (
            "    ensures after.value == value;\n",
            "    ensures after.value == old(before.value);\n",
            "(in generic_resources::write)`",
        ),
        (
            "    ensures after.value == x;\n",
            "    ensures after.value == 0u32;\n",
            "(in generic_resources::set_and_get)`",
        ),
    ] {
        assert!(RESOURCE_SIDECAR.contains(before), "{before}");
        let invalid = RESOURCE_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the cell does not justify must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

const STRUCT_VALUE_SIDECAR: &str =
    include_str!("../../design/charon-trial/generic-struct-values/values.click");

// A generic function over a value of `T` is called at a `Copy` struct, and
// its contract compares the struct values whole: every field of one equal to
// the same field of the other. A struct's value is never its first field's.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.1s in the parallel gate"]
fn charon_generic_calls_at_a_copy_struct_compare_whole_struct_values() {
    let p = Project::from_fixture("design/charon-trial/generic-struct-values");
    fs::write(p.root.join("borrow.click"), STRUCT_VALUE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    // `copy_pair` states the whole struct. Its fields, joined by `and` or as
    // separate clauses, need no written proof either.
    for claim in [
        "    ensures *dst == *src;\n",
        "    ensures dst.x == src.x and dst.y == src.y;\n",
        "    ensures dst.x == src.x;\n    ensures dst.y == src.y;\n",
    ] {
        assert!(STRUCT_VALUE_SIDECAR.contains("    ensures *dst == *src;\n"));
        let sidecar = STRUCT_VALUE_SIDECAR.replacen("    ensures *dst == *src;\n", claim, 1);
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .unwrap_or_else(|error| panic!("{claim}: {error:?}"));
    }
    for (before, after, expected) in [
        // The exchange moves `b`'s `x` into `a`, so `b.x` changed.
        (
            "    ensures b.x == old(a.x);",
            "    ensures b.x == old(b.x);",
            "(in generic_struct_values::swap_pairs)`",
        ),
        // A copy of one field does not make the structs equal.
        (
            "    ensures dst.x == src.x;\n}",
            "    ensures *dst == *src;\n}",
            "(in generic_struct_values::copy_first)`",
        ),
        // Neither does it make a second field equal.
        (
            "    ensures dst.x == src.x;\n}",
            "    ensures dst.x == src.x and dst.y == src.y;\n}",
            "(in generic_struct_values::copy_first)`",
        ),
    ] {
        assert!(STRUCT_VALUE_SIDECAR.contains(before), "{before}");
        let invalid = STRUCT_VALUE_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}
