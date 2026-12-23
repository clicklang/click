# A pointer offset wraps at 64 bits

Constant offsets combine modulo `2^64`, as addresses do. These three add up to
exactly `2^64`.

```click
theorem wraps(p: uint8*) {
    ensures ((p + 9223372036854775807u64) + 9223372036854775807u64) + 2u64 == p
    by { close(); }
}
```

```expect
pass
```
