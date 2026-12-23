# A widened negative value stays negative when read signed

A control for `signed_arithmetic_over_a_widened_narrow_value_is_defined.md`:
`(a as uint64) as int64` is negative when the `int8` `a` is, so adding one to
it need not give a positive value.

```click
theorem not_a_zero_extension(a: int8) {
    ensures 1i64 <= ((((a as uint64) as int64) + 1i64) as int64) by { close(); }
}
```

```expect
fail: could not establish `1i64 <= (((a as uint64) as int64 + 1i64) as int64)`
```
