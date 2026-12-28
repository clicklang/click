# A literal compared with a 128-bit value takes its format

A small literal such as `0` starts as an `int32` constant and converts
to the format of a 128-bit operand. Thus `0 < v` on an `int128` reads
as `0 < to_integer(v)`. Against a known `uint128`, a larger bare numeral
also takes that format, including values that would otherwise default to
`int64` or `uint64`. A suffix retains its type
(`uintn_reject_wide_suffix.md`).

`a_literal_compared_with_a_128_bit_value_bounds_nothing_more.md` is the
refused counterpart.

```click
theorem positive_is_nonnegative_int128(v: int128) {
    requires 0 < v;
    ensures 0 <= v;
}

theorem positive_is_nonnegative_uint128(v: uint128) {
    requires 0 < v;
    ensures 0 <= v;
    ensures v != 0;
}

function high<T: uintn>(x: T, k: T) -> T { x >> k }

theorem wide_results() {
    let top: uint128 = 170141183460469231731687303715884105728;
    let low = top >> 96;
    ensures low == 2147483648;
    ensures 18446744073709551615 == (low * low * 4 - 1 : uint128);
    ensures high<uint128>(top, 64) == 9223372036854775808 by {
        reveal(high<uint128>(top, 64));
        close();
    }
}

theorem shifted_bound_int128(v: int128) {
    requires 5 < v;
    ensures 4 < v;
    ensures v > -3;
}
```

```expect
pass
```
