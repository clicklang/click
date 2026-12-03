# Equality with a positive divisor does not preserve a remainder

```click
theorem not_a_strict_bound(n: uint64) {
    requires n <= 4u64;
    ensures n % 4u64 == n by { deduce(n <= 4u64); }
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
