# A callback must be defined where the conclusion applies it

```click
theorem reflexive(f: fn(int32) -> int32, x: int32) {
    ensures f(x) == f(x);
}
theorem test() {
    ensures 1 == 1 by { apply(reflexive(|i: int32| -> int32 { i + 1 }, 2147483647)); }
}
```

```expect
fail: has an unproved obligation
```
