# Float inequality keeps its polarity in propositions and Boolean values

```click
function different32(x: float, y: float) -> Bool { if not ieee_eq(x, y) { true } else { false } }
function different64(x: double, y: double) -> Bool { if not ieee_eq(x, y) { true } else { false } }

theorem float_inequality() {
    ensures float32_from_bits(0x3f800000) != float32_from_bits(0x40000000) by { close(); }
    ensures float64_from_bits(0x3ff0000000000000) != float64_from_bits(0x4000000000000000) by { close(); }
    ensures different32(float32_from_bits(0x3f800000), float32_from_bits(0x40000000)) by { reveal(different32(float32_from_bits(0x3f800000), float32_from_bits(0x40000000))); close(); }
    ensures different64(float64_from_bits(0x3ff0000000000000), float64_from_bits(0x4000000000000000)) by { reveal(different64(float64_from_bits(0x3ff0000000000000), float64_from_bits(0x4000000000000000))); close(); }
    ensures not different32(float32_from_bits(0), float32_from_bits(0x80000000)) by { reveal(different32(float32_from_bits(0), float32_from_bits(0x80000000))); close(); }
    ensures not different64(float64_from_bits(0), float64_from_bits(0x8000000000000000)) by { reveal(different64(float64_from_bits(0), float64_from_bits(0x8000000000000000))); close(); }
    ensures different32(float32_from_bits(0x7fc00123), float32_from_bits(0x7fc00123)) by { reveal(different32(float32_from_bits(0x7fc00123), float32_from_bits(0x7fc00123))); close(); }
    ensures different64(float64_from_bits(0x7ff8000000000123), float64_from_bits(0x7ff8000000000123)) by { reveal(different64(float64_from_bits(0x7ff8000000000123), float64_from_bits(0x7ff8000000000123))); close(); }
}
```

```expect
pass
```
