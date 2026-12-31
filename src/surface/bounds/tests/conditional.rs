use super::*;

const FAMILY: &str = "
    bound Release<T> { predicate ready(value: T); }
    spec enum Maybe<T> { None, Some(T) }
    predicate ready_for<U: Release>(m: Maybe<U>) {
        match m { Maybe::None => true, Maybe::Some(x) => Release::ready(x), }
    }
    instance<T: Release> Release<Maybe<T>> { predicate ready = ready_for; }";

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 1.32s in parallel"]
fn an_imported_constructor_uses_the_callers_payload_instance() {
    let client = "
        spec enum Flag { Clear, Set }
        predicate set(x: Flag) { x == Flag::Set }
        instance Release<Flag> { predicate ready = set; }
        predicate outer(x: Maybe<Maybe<Flag>>) { Release::ready(x) }";
    project(FAMILY, client).unwrap();
    let cycle = client.replace("x == Flag::Set", "not outer(Maybe::Some(Maybe::Some(x)))");
    let error = project(FAMILY, &cycle).unwrap_err();
    assert!(error.message().contains("recursive predicate"), "{error}");
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 1.41s in parallel"]
fn the_instance_checks_its_own_premises_even_if_the_body_does_not_use_them() {
    let family = FAMILY.replace("= ready_for;", "= always;");
    let family = format!("{family} predicate always<X>(m: Maybe<X>) {{ true }}");
    for (ty, expected) in [("A", "A: Release"), ("int32", "no instance of `Release`")] {
        let client = format!("predicate outer<A>(m: Maybe<Maybe<{ty}>>) {{ Release::ready(m) }}");
        let error = project(&family, &client).unwrap_err();
        assert!(error.message().contains(expected), "{error}");
    }
    let stronger = FAMILY.replace("instance<T: Release>", "instance<T>");
    let error = parser::parse(&stronger).unwrap_err();
    assert!(error.message().contains("stronger bound"), "{error}");
}

#[test]
fn instance_heads_are_structural_and_disjoint_in_either_order() {
    let exact = "predicate always(m: Maybe<int32>) { true }
        instance Release<Maybe<int32>> { predicate ready = always; }";
    for source in [format!("{FAMILY} {exact}"), format!("{exact} {FAMILY}")] {
        let error = parser::parse_file_items(&source).unwrap_err();
        assert!(error.message().contains("overlapping"), "{error}");
    }
    for pattern in ["T", "Maybe<Maybe<T>>", "Maybe<int32>"] {
        let source = FAMILY.replace("Release<Maybe<T>>", &format!("Release<{pattern}>"));
        let error = parser::parse_file_items(&source).unwrap_err();
        assert!(error.message().contains("one datatype"), "{error}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 0.57s in parallel"]
fn a_generic_function_binding_only_calls_the_selected_payload_operation() {
    let source = "
        spec enum Maybe<T> { None, Some(T) }
        bound Count<T> { function count(x: T) -> Integer; }
        function first<A: Count, B: Count>(x: A, y: B) -> Integer { Count::count(x) }
        function forward<L: Count, R: Count>(l: L, r: R) -> Integer { first(r, l) }
        function total<U: Count>(m: Maybe<U>) -> Integer {
            match m { Maybe::None => 0, Maybe::Some(y) => forward(m, y), }
        }
        instance<A: Count> Count<Maybe<A>> { function count = total; }";
    parser::parse(source).unwrap();
    // The same arguments flow through both helpers. Only the slot ultimately
    // inspected by Count::count determines whether there is a cycle.
    let error = parser::parse(&source.replace("first(r, l)", "first(l, r)")).unwrap_err();
    assert!(error.message().contains("circular operation"), "{error}");
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 0.64s in parallel"]
fn a_law_can_rely_on_the_same_observation_of_a_strict_child() {
    let source = "
        bound Parent<T> { predicate seen(v: T); }
        bound Test<T> extends Parent<T> {
            law checked(v: T) { requires Parent::seen(v); ensures Parent::seen(v); }
        }
        spec enum Maybe<T> { None, Some(T) }
        predicate check<U: Parent>(x: Maybe<U>) {
            match x { Maybe::None => true, Maybe::Some(y) => Parent::seen(y), }
        }
        predicate valid<U: Parent>(x: Maybe<U>) { check(x) }
        theorem holds<U: Parent>(x: Maybe<U>) { requires valid(x); ensures valid(x); }
        instance<X: Parent> Parent<Maybe<X>> { predicate seen = valid; }
        instance<X: Test> Test<Maybe<X>> { law checked = holds; }";
    parser::parse(source).unwrap();
    let error = parser::parse(&source.replace("X: Test", "X: Parent")).unwrap_err();
    assert!(error.message().contains("independent of memory"), "{error}");
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 0.53s in parallel"]
fn a_constructor_checks_value_bounds_in_both_logic_and_resource_scopes() {
    let declarations = "
        spec enum Maybe<T> { None, Some(T) }
        bound Key<T> extends Copy<T> {}
        bound Label<T> {}
        instance<X: Copy> Label<Maybe<X>> {}
        predicate labelled<T: Label>(x: T) { true }";
    for body in [
        "predicate p<K: Key>(x: Maybe<K>) { labelled(x) }",
        "abstract resource ticket<T: Label>();
         resource nested<K: Key>() { owns ticket<Maybe<K>>(); }",
    ] {
        project(declarations, body).unwrap();
        let error = project(declarations, &body.replace("K: Key", "K: TrivialDrop")).unwrap_err();
        assert!(error.message().contains("K: Copy"), "{error}");
    }
    let error =
        parser::parse(&format!("{declarations} instance Key<Maybe<int32>> {{}}")).unwrap_err();
    assert!(error.message().contains("Maybe<int32>: Copy"), "{error}");
}

#[test]
fn compiler_evidence_is_local_to_a_program_parameter() {
    let key = String::from("T");
    let catalog = Catalog::for_source(ResourceBounds::default(), std::iter::once(&key));
    let env = ClickFunctionEnvironment::new(&[]);
    let check = |ty: ClickType, scope: &TypeBounds| {
        generics::check_requirements(
            &TypeBound::from(["Copy".to_owned()]),
            &ty,
            env.datatypes().unwrap(),
            &catalog,
            scope,
        )
    };
    let program = |p| {
        ClickType::Program(InterfaceType::Parameter(
            crate::kernel::TypeParameterName::intern(p),
        ))
    };
    check(program("T"), &NO_TYPE_BOUNDS).unwrap();
    assert!(check(program("U"), &NO_TYPE_BOUNDS).is_err());
    assert!(check(ClickType::Parameter(key.clone()), &NO_TYPE_BOUNDS).is_err());
    // A same-named C resource parameter can itself have a program type.
    let local = TypeBounds::from([(key, TypeBound::new())]);
    assert!(check(program("T"), &local).is_err());
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 0.61s in parallel"]
fn a_law_witness_cannot_obtain_itself_through_another_instance() {
    let source = "
        spec enum Maybe<T> { None, Some(T) }
        bound Id<T> {
            function id(x: T) -> T;
            law keep(v: T) { ensures id(v) == v; }
        }
        function identity<X>(x: Maybe<X>) -> Maybe<X> { x }
        bound Outer<T> {}
        instance<U: Id> Outer<Maybe<U>> {}
        theorem through<A: Outer>(z: A) { ensures z == z; }
        theorem holds<Y: Id>(y: Maybe<Y>) {
            ensures identity(y) == y by { reveal(identity(y)); close(); }
        }
        instance<U: Id> Id<Maybe<U>> { function id = identity; law keep = holds; }
        theorem works<T: Id>(x: Maybe<T>) {
            ensures Id::id(x) == x by { apply(Id::keep(x)); close(); }
        }";
    verification::verify_click_theorems(source).unwrap();
    let circular = source.replace(
        "reveal(identity(y));",
        "apply(through<Maybe<Maybe<Y>>>(Maybe::Some(y))); reveal(identity(y));",
    );
    let error = verification::verify_click_theorems(&circular).unwrap_err();
    assert!(
        error.message().contains("Id<Maybe<Y>>` is unavailable"),
        "{error}"
    );
}
