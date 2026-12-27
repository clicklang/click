# Bitwise AND is defined for every uint128

```click
theorem conjunction_is_undefined(a: uint128) {
    ensures not defined(a & a) by { close(); }
}
```

```expect
fail: could not establish `not defined
```
