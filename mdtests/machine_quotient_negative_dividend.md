# A signed remainder need not be nonnegative

```click
theorem missing_nonnegative_dividend(n: int32, d: int32) {
    requires n < 0;
    requires 0 < d;
    ensures 0 <= n % d by { deduce(n < 0, 0 < d); }
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
