# An Integer observation is a boundary for machine arithmetic

```click
theorem invalid(x: uint32) {
    ensures (to_integer(x) + 1 : uint32) > x;
}
```

```expect
fail: has type `Integer`
```
