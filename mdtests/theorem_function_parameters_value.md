# A parameter denotes a value even when a callback is present

```click
theorem reflexive(f: fn(int32) -> int32, x: int32) {
    ensures defined(x);
}
theorem test(p: int32*) {
    ensures defined(p[0]) by { apply(reflexive(|i: int32| -> int32 { i }, p[0])); }
}
```

```expect
fail: could not establish
```
