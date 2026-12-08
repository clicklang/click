# A `Bool` pure function states a claim

A pure function may return `Bool` and take `Bool` parameters. Its body is a
`Bool` value: `true`, `false`, a comparison, `and`, `or`, `not` and
`implies` of `Bool` values, a conditional whose branches are `Bool` values,
or a call of another `Bool` function. A comparison or connective written as
a value is its truth value: `x > 0 and x < 10` is
`if x > 0 { if x < 10 { true } else { false } } else { false }`.

A `Bool` function may recurse on an `int32` measure, as an `int32` one may.

A call of a `Bool` function written where a proposition is expected means
`call == true`, as does a `Bool` parameter written alone, so `ensures
in_range(3);` and `requires flag;` are claims. Predicates are unchanged.

```click
function positive(x: int32) -> Bool { x > 0 }
function in_range(x: int32) -> Bool { x > 0 and x < 10 }
function outside(x: int32) -> Bool { not in_range(x) }
function choose(flag: Bool, x: int32) -> Bool {
    if flag { positive(x) } else { false }
}

function even(n: int32) -> Bool
    decreases n
{
    if n <= 0 { true } else { not even(n - 1) }
}

theorem two_is_even() {
    ensures even(2) by {
        reveal(even(2));
        reveal(even(1));
        reveal(even(0));
        close();
    }
}

theorem three_is_in_range() {
    ensures in_range(3) by {
        reveal(in_range(3));
        close();
    }
}

theorem twelve_is_outside() {
    ensures outside(12) by {
        reveal(outside(12));
        reveal(in_range(12));
        close();
    }
}

theorem chosen_positive(flag: Bool, x: int32) {
    requires flag;
    requires x > 0;
    ensures choose(flag, x) by {
        reveal(choose(flag, x));
        reveal(positive(x));
        close();
    }
}

theorem unchosen(x: int32) {
    ensures choose(false, x) == false by {
        reveal(choose(false, x));
        close();
    }
}

function guarded_head(flag: Bool, a: int32[]) -> Bool {
    if flag { a[0] == 7 } else { false }
}

theorem nested_call(x: int32, a: int32[]) {
    requires x > 0;
    requires viewable(a[0..1]);
    requires a[0] == 7;
    ensures guarded_head(positive(x), a) by {
        reveal(guarded_head(positive(x), a));
        reveal(positive(x));
        close();
    }
}

theorem nested_instance(x: int32, a: int32[]) {
    requires viewable(a[0..1]);
    requires forall (y: int32) { guarded_head(positive(y), a) };
    ensures guarded_head(positive(x), a) by {
        instantiate(forall (y: int32) { guarded_head(positive(y), a) }, x);
        close();
    }
}

function present(p: int32*) -> Bool { p != 0 }

theorem nested_pointer_instance(p: int32*, a: int32[]) {
    requires viewable(a[0..1]);
    requires forall (q: int32*) { guarded_head(present(q), a) };
    ensures guarded_head(present(p), a) by {
        instantiate(forall (q: int32*) { guarded_head(present(q), a) }, p);
        close();
    }
}
```

```expect
pass
```
