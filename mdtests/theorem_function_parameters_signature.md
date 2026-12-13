# A theorem callback must match its signature

```click
theorem reflexive(f: fn(int32) -> int32, x: int32) {
    ensures f(x) == f(x);
}
theorem test(x: int32) {
    ensures x == x by { apply(reflexive(|i: Integer| -> Integer { i }, 0)); }
}
```

```expect
fail: callback `f` expects fn(int32) -> int32
```
