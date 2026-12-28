# A wide range covers items past `int32`

An `int32` item is never at least 3000000000, so quantifying over `int32`
proved any property of this range and refuted that it has an item, and with
the two `0 == 1`.

```click
theorem c(n: int64) {
    requires n == 3000000002i64;
    ensures (3000000000i64..n).all(|k| { k == 5i64 });
}
```

```expect
fail: could not establish `(3000000000i64..n).all(|k| { k == 5i64 })`
```
