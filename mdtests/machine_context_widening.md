# A wide binding cannot silently widen a narrower sum

```click
theorem invalid(x: uint32) {
    let next: uint64 = x + 1;
    ensures next == (x as uint64) + 1;
}
```

```expect
fail: `uint64` arithmetic needs `uint64` operands, but `x` has type `uint32`. Write `(x as uint64)`
```
