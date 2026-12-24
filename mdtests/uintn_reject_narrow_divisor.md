# Narrow division checks the divisor before widening its inputs

```click
function invalid(x: uint8) -> uint8 {
    (x / (2 : uint16) : uint8)
}
```

```expect
fail: `uint8` arithmetic needs `uint8` operands
```
