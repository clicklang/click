# A wrapped pointer offset is not zero

The two offsets add up to `2^64 - 2`, not to a multiple of `2^64`, so the sum
is not `p`.

```click
theorem not_p(p: uint8*) {
    ensures p == (p + 9223372036854775807u64) + 9223372036854775807u64
    by { close(); }
}
```

```expect
fail: could not establish
```
