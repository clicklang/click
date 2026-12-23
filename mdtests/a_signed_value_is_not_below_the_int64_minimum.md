# A signed value is not converted to a wide literal's type

`9223372036854775808` is above the `int64` maximum, so C types it `uint64`.
Read as a C comparison, each claim converted its signed value to `uint64`,
where `5` is below `2^63` and `-1` is above it. The true counterpart is
`a_signed_value_is_above_the_int64_minimum.md`.

```c filename=five.c
long five(void) { return 5; }
```

```click
verifying "five.c";
int64 five() {
    ensures result < -9223372036854775808;
}
```

```expect
fail: result < -9223372036854775808
```
