# A machine-valued fold's accumulator step is owed where it is stated

`a + 1` overflows for some `a`, so the fold has no value for every `n`. The
refusal names the condition; it used to be an internal error.

```click
theorem count(n: int32) {
    ensures (0..n).fold((0 : int32), |a, k| { a + 1 }) == n;
}
```

```expect
fail: it denotes a value only where 1 condition of its evaluation holds
```
