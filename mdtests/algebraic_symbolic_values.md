# symbolic algebraic values

Algebraic datatypes are first-class Click types: a pure theorem can quantify
over an arbitrary value, compare it structurally, and eliminate it with an
exhaustive match. This fixture deliberately contains no C program.

```click
spec enum Maybe<T> {
    None,
    Some(T),
}

function wrap(value: int32) -> Maybe<int32> {
    Maybe<int32>::Some(value)
}

function value_or(m: Maybe<int32>, fallback: int32) -> int32 {
    match m {
        Maybe::None => fallback,
        Maybe::Some(value) => value,
    }
}

function rebuild(m: Maybe<int32>) -> Maybe<int32> {
    match m {
        Maybe::None => Maybe<int32>::None,
        Maybe::Some(value) => Maybe<int32>::Some(value),
    }
}

function inferred_let(value: int32) -> Maybe<int32> {
    let m = wrap(value);
    m
}

function annotated_let(value: int32) -> Maybe<int32> {
    let m: Maybe<int32> = Maybe<int32>::Some(value);
    m
}

function chained_let(value: int32) -> Maybe<int32> {
    let first = wrap(value);
    let second = first;
    second
}

function match_through_let(value: int32, fallback: int32) -> int32 {
    let m = wrap(value);
    match m {
        Maybe::None => fallback,
        Maybe::Some(inner) => inner,
    }
}

predicate same_maybe(left: Maybe<int32>, right: Maybe<int32>) {
    left == right
}

theorem maybe_reflexive(m: Maybe<int32>) {
    ensures m == m by close();
}

theorem maybe_match_is_total(m: Maybe<int32>) {
    ensures match m {
        Maybe::None => 0,
        Maybe::Some(value) => value,
    } == match m {
        Maybe::None => 0,
        Maybe::Some(value) => value,
    } by close();
}

theorem maybe_match_rebuilds(m: Maybe<int32>) {
    ensures match m {
        Maybe::None => Maybe<int32>::None,
        Maybe::Some(value) => Maybe<int32>::Some(value),
    } == m by close();
}

theorem algebraic_function_result(value: int32) {
    ensures wrap(value) == Maybe<int32>::Some(value) by {
        reveal(wrap(value));
        close();
    }
    ensures wrap(value) == wrap(value) by close();
}

theorem algebraic_lets_are_first_class(value: int32, fallback: int32) {
    ensures inferred_let(value) == Maybe<int32>::Some(value) by {
        reveal(inferred_let(value)); rewrite(inferred_let(value), (let m = wrap(value); m));
        reveal(wrap(value));
        close();
    }
    ensures annotated_let(value) == Maybe<int32>::Some(value) by {
        reveal(annotated_let(value));
        close();
    }
    ensures chained_let(value) == Maybe<int32>::Some(value) by {
        reveal(chained_let(value)); rewrite(chained_let(value), (let first = wrap(value); (let second = first; second)));
        reveal(wrap(value));
        close();
    }
    ensures match_through_let(value, fallback) == value by {
        reveal(match_through_let(value, fallback)); rewrite(match_through_let(value, fallback), ((let m = wrap(value); match m { Maybe::None() => fallback, Maybe::Some(inner) => inner }) as int32));
        reveal(wrap(value));
        close();
    }
}

theorem algebraic_function_parameter(m: Maybe<int32>, fallback: int32) {
    ensures value_or(m, fallback) == value_or(m, fallback) by close();
    ensures rebuild(m) == m by {
        reveal(rebuild(m)); rewrite(rebuild(m), match m { Maybe::None() => Maybe<int32>::None(), Maybe::Some(value) => Maybe<int32>::Some(value) });
        close();
    }
}

theorem algebraic_predicate_parameter(m: Maybe<int32>) {
    ensures same_maybe(m, m) by close();
}

theorem algebraic_identity_is_stable(left: Maybe<int32>, right: Maybe<int32>) {
    requires left == right;
    ensures left == right by {
        close();
    }
}

theorem apply_algebraic_identity(m: Maybe<int32>) {
    ensures m == m by {
        apply(maybe_reflexive(m));
    }
}

theorem apply_algebraic_constructor(value: int32) {
    ensures Maybe<int32>::Some(value) == Maybe<int32>::Some(value) by {
        apply(maybe_reflexive(Maybe<int32>::Some(value)));
    }
}

theorem apply_algebraic_function_result(value: int32) {
    ensures wrap(value) == wrap(value) by {
        apply(maybe_reflexive(wrap(value)));
    }
}

theorem maybe_constructor_congruence(left: int32, right: int32) {
    requires left == right;
    ensures Maybe<int32>::Some(left) == Maybe<int32>::Some(right) by close();
}

theorem maybe_constructor_injectivity(left: int32, right: int32) {
    requires Maybe<int32>::Some(left) == Maybe<int32>::Some(right);
    ensures left == right by close();
}

theorem maybe_pointer_constructor_rules(left: int32*, right: int32*) {
    requires left == right;
    ensures Maybe<int32*>::Some(left) == Maybe<int32*>::Some(right) by close();
}

theorem maybe_pointer_constructor_injectivity(left: int32*, right: int32*) {
    requires Maybe<int32*>::Some(left) == Maybe<int32*>::Some(right);
    ensures left == right by close();
}

theorem maybe_constructor_disjointness_is_checked(value: int32) {
    requires Maybe<int32>::None == Maybe<int32>::Some(value);
    ensures 0 == 1 by close();
}
```

```expect
pass
```
