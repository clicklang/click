# `enumerate` requires a directly held equality

The first instance uses the held equality in reverse. The next would require
chaining two equalities through `middle`. Enumeration reports that missing
leaf so it can be proved separately with `have`.

```click
function f(x: int32) -> int32 { x }

theorem missing_instance(middle: int32) {
    requires 0 == f(0);
    requires f(1) == middle;
    requires middle == 1;
    ensures forall (k: int32) { 0 <= k and k < 2 implies k < 2 and f(k) == k } by {
        enumerate();
    }
}
```

```expect
fail: `enumerate()` could not prove `f(1) == 1`
```
