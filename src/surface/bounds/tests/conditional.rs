use super::*;

const FAMILY: &str = "
    bound Release<T> { predicate ready(value: T); }
    spec enum Maybe<T> { None, Some(T) }
    predicate ready_for<U: Release>(m: Maybe<U>) {
        match m { Maybe::None => true, Maybe::Some(x) => Release::ready(x), }
    }
    instance<T: Release> Release<Maybe<T>> { predicate ready = ready_for; }";

#[test]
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

#[test]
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
        let error = parser::parse(&source).unwrap_err();
        assert!(error.message().contains("overlapping"), "{error}");
    }
    for pattern in ["T", "Maybe<Maybe<T>>", "Maybe<int32>"] {
        let source = FAMILY.replace("Release<Maybe<T>>", &format!("Release<{pattern}>"));
        let error = parser::parse(&source).unwrap_err();
        assert!(error.message().contains("one datatype"), "{error}");
    }
    let growing = FAMILY.replace(
        "Release::ready(x)",
        "Release::ready<Maybe<Maybe<U>>>(Maybe::Some(m))",
    );
    let error = parser::parse(&growing).unwrap_err();
    assert!(error.message().contains("recursive predicate"), "{error}");
}

#[test]
fn a_generic_function_binding_only_calls_the_selected_payload_operation() {
    let source = "
        spec enum Maybe<T> { None, Some(T) }
        bound Count<T> { function count(x: T) -> Integer; }
        function forward<A: Count>(x: A) -> Integer { Count::count(x) }
        function total<U: Count>(m: Maybe<U>) -> Integer {
            match m { Maybe::None => 0, Maybe::Some(y) => forward(y), }
        }
        instance<A: Count> Count<Maybe<A>> { function count = total; }";
    parser::parse(source).unwrap();
    let error = parser::parse(&source.replace("forward(y)", "forward(m)")).unwrap_err();
    assert!(error.message().contains("circular operation"), "{error}");
}

#[test]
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
