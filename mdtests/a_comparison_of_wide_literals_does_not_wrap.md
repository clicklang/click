# A sum of wide literals does not wrap in a comparison

The operands are Integers, so the sum is 2^64. Read as C's `uint64` sum it
was zero, and this false claim verified. The true counterpart is
`a_comparison_of_wide_literals_is_exact.md`.

```click
theorem wide_literal_sum_wraps() {
    ensures 18446744073709551615 + 1 == 0 by { close(); }
}
```

```expect
fail: `close()` failed
```
