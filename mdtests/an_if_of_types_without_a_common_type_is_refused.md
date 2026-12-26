# An if of types without a common type is refused

No conversion here takes a 128-bit operand beside a narrower one, so the
branches need a written conversion, whether or not the guard is closed.

```click
theorem mixed(x: int32, y: uint128) {
    ensures to_integer(if 1 == 1 { x } else { y }) == to_integer(x);
}
```

```expect
fail: `if` branches have types int32 and uint128, which have no common type; convert one to the other's type
```
