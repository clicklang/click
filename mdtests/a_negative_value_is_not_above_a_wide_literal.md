# A negative value is not above a wide literal

`-1` converted to `uint64` is above `9223372036854775808`, but the claim is
about the value `-1`.

```click
theorem negative_above_wide_literal(x: int64) {
    requires x == -1;
    ensures x > 9223372036854775808 by { close(); }
}
```

```expect
fail: `close()` failed
```
