# A pointer distance one element below the limit is refused

One element nearer, the distance fits:
`a_pointer_distance_within_one_object_is_defined_in_range.md`.

```click
theorem too_far_down(p: int32*, a: int64, b: int64) {
    requires p != 0;
    requires a == -1152921504606846977i64 and b == 1152921504606846976i64;
    ensures defined((p + a) - (p + b)) by { close(); }
}
```

```expect
fail: their distance in bytes must be from -9223372036854775808 to 9223372036854775807
```
