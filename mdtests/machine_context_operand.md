# An annotation cannot convert an independently typed operand

```click
theorem invalid(x: uint32) {
    ensures type_of((x + 1u64 : uint32)) == type(uint32);
}
```

```expect
fail: has type `uint64`
```
