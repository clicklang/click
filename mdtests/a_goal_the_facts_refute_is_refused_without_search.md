# A goal the facts refute is refused without search

The facts put `(x & 1u64)` in the class of `1` and `f` in the class of `0`, so
the claim `(x & 1u64) == f` does not hold. `close()` reads the two classes and
refuses it before trying any rewrite chain, function evaluation or transport.

```click
theorem wrong_low_bit(x: uint64, p: uint64, f: uint64) {
    requires x == (p | 1u64);
    requires (x & 1u64) == 1u64;
    requires f == 0u64;
    ensures (x & 1u64) == f;
}
```

```expect
fail: could not establish `(x & 1u64) == f`
```
