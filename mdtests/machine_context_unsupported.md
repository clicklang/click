# A machine context refuses unsupported 128-bit arithmetic

```click
theorem invalid() {
    ensures type_of((1 + 2 : uint128)) == type(uint128);
}
```

```expect
fail: arithmetic at `uint128` is not supported
```
