# A signed operation keeps each overflow obligation

```click
theorem invalid(z: int32) {
    requires z == 2147483647;
    ensures ((z + 1) - 1 : int32) == z;
}
```

```expect
fail: must not overflow
```
