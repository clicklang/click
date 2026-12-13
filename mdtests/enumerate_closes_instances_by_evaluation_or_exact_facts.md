# `enumerate` closes instances by evaluation or exact facts

`enumerate()` reads a constant range for each binder from the guard of every
implication leaf, then checks each instance in range order. An instance whose
guard folds to true leaves its conclusion; a conjunction splits; each leaf
either evaluates to true with no facts, as `k * k < 10` does at every `k`, or
matches an available fact. Equality leaves match in either orientation:
`f(0) == 0` is held as written, and `f(1) == 1` uses `1 == f(1)`. A guard no
integer satisfies has no instance to check. A `uint64` binder with no stated
lower bound starts at zero.

`enumerate_refuses_an_instance_requiring_transitivity.md` checks the first missing leaf.

```click checked-only
function f(x: int32) -> int32 { x }

theorem evaluated() {
    ensures forall (k: int32) { 0 <= k and k < 4 implies to_integer(k * k) < 10 } by {
        enumerate();
    }
}

theorem held_instances() {
    requires f(0) == 0;
    requires 1 == f(1);
    ensures forall (k: int32) { 0 <= k and k < 2 implies f(k) == k and k < 2 } by {
        enumerate();
    }
}

theorem mirrored_comparisons(a: double, b: double, m: Integer, n: Integer, x: Bool, y: Bool) {
    requires b == a;
    requires n == m;
    requires y == x;
    ensures forall (k: int32) { 0 <= k and k < 1 implies a == b and m == n and x == y } by {
        enumerate();
    }
}

spec enum Choice { A, B, }

theorem mirrored_values(p: int32*, q: int32*, left: Choice, right: Choice) {
    requires q == p;
    requires right == left;
    ensures forall (k: int32) { 0 <= k and k < 1 implies p == q and left == right } by {
        enumerate();
    }
}

theorem singleton_guards() {
    requires f(2) == 2;
    ensures forall (k: int32) { k == 2 implies f(k) == k } by {
        enumerate();
    }
    ensures forall (k: int32) { 2 == k implies f(k) == k } by {
        enumerate();
    }
    ensures forall (k: int32) { k == -2 implies k < 0 } by {
        enumerate();
    }
    ensures forall (k: uint64) { 9223372036854775807u64 == k implies k > 0u64 } by {
        enumerate();
    }
}

theorem sparse_instances() {
    requires f(0) == 0;
    requires f(1000000) == 1000000;
    ensures forall (k: int32) {
        (k == 0 implies f(k) == 0) and
        (k == 1000000 implies f(k) == 1000000)
    } by {
        enumerate();
    }
}

theorem empty_range() {
    ensures forall (k: int32) { 0 <= k and k < 0 implies f(k) == 7 } by {
        enumerate();
    }
}

theorem unsigned_from_zero() {
    ensures forall (k: uint64) { k <= 2u64 implies k < 3u64 } by {
        enumerate();
    }
}

termination by { check_termination_callbacks(); close(); }
```

```expect
pass
```
