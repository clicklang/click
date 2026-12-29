# A converted conditional beside a 128-bit word is refused

No 64-bit word compares with a 128-bit one without a written conversion, and a
converted `if` is no exception.

```click
theorem c(a: uint32, b: uint32, d: int32, q: int128) {
    ensures ((if d == 1 { a } else { b }) as int64) == q;
}
```

```expect
fail: cannot compare `int64` and `int128` with `==`
```
