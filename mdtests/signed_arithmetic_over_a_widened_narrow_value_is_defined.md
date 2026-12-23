# Signed arithmetic over a widened narrow value is defined

`(a as uint64) as int64` keeps the bits of the 64-bit conversion, so for an
8- or 16-bit `a` it is the value of `a`. Stating the range of signed
arithmetic over it used to stop the verifier with a panic.

```click
theorem widened_int8(a: int8) {
    ensures ((((a as uint64) as int64) + 1i64) as int64) == ((((a as uint64) as int64) + 1i64) as int64);
}

theorem widened_uint16(a: uint16) {
    ensures ((((a as uint64) as int64) * 2i64) as int64) == ((((a as uint64) as int64) * 2i64) as int64);
}
```

```expect
pass
```
