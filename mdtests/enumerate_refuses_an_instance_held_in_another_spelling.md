# `enumerate` refuses an instance held in another spelling

The companion of `enumerate_closes_instances_by_evaluation_or_exact_facts.md`.
An instance that does not evaluate to true must be an exact available fact.
`1 == f(1)` states the `k == 1` instance with its sides swapped, which is not
the instance `f(1) == 1`, so `enumerate` refuses rather than searching for an
equivalent fact. Restate it first, for example with `have f(1) == 1 by
close();`, or prove the instance with `have`.

```click
function f(x: int32) -> int32 { x }

theorem mirrored_instance() {
    requires f(0) == 0;
    requires 1 == f(1);
    ensures forall (k: int32) { 0 <= k and k < 2 implies k < 2 and f(k) == k } by {
        enumerate();
    }
}
```

```expect
fail: `enumerate()` could not prove `f(1) == 1`
```
