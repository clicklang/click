# Generic calls use the types of the fold's two variables

The index `k` and accumulator `a` can have different types. The first
two folds have identical bodies. The declaration fixes the type of `a`,
which is the independent argument to `first`. A fold can also get an
`Integer` accumulator from its body, and an alias keeps the result type.

```click
function first<T>(x: T, y: T) -> T { x }

function machine(lo: int32, hi: int32) -> int32 {
    (lo..hi).fold(0, |a, k| { first(k + 1, a) })
}

function unbounded(lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |a, k| { first(k + 1, a) })
}

function callback(lo: int32, hi: int32) -> Integer {
    let step = |a: Integer, k: int32| -> Integer { first(k + 1, a) };
    (lo..hi).fold(0, step)
}

function wide(lo: uint64, hi: uint64) -> Integer {
    (lo..hi).fold(0, |a, k| { first(a + 1, a) + to_integer(first(k + 1u64, k)) })
}

function mathematical(lo: Integer, hi: Integer) -> Integer {
    (lo..hi).fold(0, |a, k| { first(k + 1, k) })
}

function observed(lo: int32, hi: int32) -> Integer {
    let v: Integer = (lo..hi).fold(lo, |a, k| { first(k + 1, a) });
    v
}

function after_fold(lo: int32, hi: int32) -> int32 {
    let v = (lo..hi).fold(0, |a, k| { a + k });
    first(v + 1, v)
}

function from_body(lo: int32, hi: int32) -> Integer {
    let v = (lo..hi).fold(0, |a, k| { first(a + 1, a) + to_integer(k) });
    first(v + 1, v)
}

theorem empty(n: int32, w: uint64, m: Integer) {
    ensures type_of(after_fold(n, n)) == type(int32);
    ensures type_of(from_body(n, n)) == type(Integer);
    ensures machine(n, n) == 0 by {
        reveal(machine(n, n));
        close();
    }
    ensures observed(n, n) == to_integer(n) by {
        reveal(observed(n, n));
        close();
    }
    ensures unbounded(n, n) == 0 by {
        reveal(unbounded(n, n));
        close();
    }
    ensures callback(n, n) == 0 by {
        reveal(callback(n, n));
        close();
    }
    ensures wide(w, w) == 0 by {
        reveal(wide(w, w));
        close();
    }
    ensures mathematical(m, m) == 0 by {
        reveal(mathematical(m, m));
        close();
    }
}
```

```expect
pass
```
