# An explicit uint64 stays typed next to a uint128

```click
theorem fixed(x: uint128) {
    ensures x == 9223372036854775808u64;
}
```

```expect
fail: cannot compare `uint128` and `uint64`
```
