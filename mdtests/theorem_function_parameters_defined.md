# An abstract function cannot prove a concrete read is defined

```click
theorem reflexive(f: fn(int32) -> int32, x: int32) {
    ensures defined(f(x));
}
theorem test(p: int32*) {
    ensures defined(p[0]) by { apply(reflexive(|i: int32| -> int32 { p[i] }, 0)); }
}
```

```expect
fail: cannot inspect an abstract theorem callback
```
