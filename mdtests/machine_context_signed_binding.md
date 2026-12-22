# A typed binding keeps intermediate signed overflow checks

```click
theorem invalid(z: int32) {
    requires z == 2147483647;
    let v: int32 = (z + 1) - 1;
    ensures v == z;
}
```

```expect
fail: must not overflow
```
