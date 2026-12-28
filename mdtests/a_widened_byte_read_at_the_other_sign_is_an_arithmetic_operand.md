# A widened byte read at the other sign is an arithmetic operand

`(a as uint64) as int64` keeps the 64 bits of the first cast, so it is `a`
again. Arithmetic on it stopped the verifier when an outer cast asked for the
operation's range.

```click
theorem same_value(a: int8) {
    requires a == -7 as int8;
    ensures ((((a as uint64) as int64) - 1i64) as int64) == -8i64;
}
theorem unsigned_byte(b: uint8) {
    requires b == 200 as uint8;
    ensures ((((b as int64) as uint64) + 1u64) as int32) == 201;
}
theorem a_signed_product(c: int16) {
    requires c == -300 as int16;
    ensures ((((c as uint64) as int64) * 2i64) as int32) == -600;
}
```

```expect
pass
```
