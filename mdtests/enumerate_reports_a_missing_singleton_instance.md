# Enumeration checks the instance selected by an equality guard

```click
function f(x: int32) -> int32 { x }

theorem missing_singleton() {
    requires f(1) == 1;
    ensures forall (k: int32) { 2 == k implies f(k) == k } by {
        enumerate();
    }
}
```

```expect
fail: `enumerate()` could not prove `f(2) == 2`
```
