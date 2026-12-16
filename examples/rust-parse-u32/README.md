# Parsing a decimal u32 from a borrowed string

`parse_u32` accepts one or more ASCII digits. Leading zeros are allowed.
A sign, whitespace, a non-ASCII digit or a value above `u32::MAX` gives
`None`. For example, `"00042"` gives `Some(42)` and `"4294967296"` gives
`None`. Call `trim_ascii()` first if the surrounding syntax permits spaces.

The contract uses three language-independent definitions in
[`click::bytes`](../../library/bytes.click).

- `decimal_value` folds the bytes into a mathematical integer.
- `decimal_u32_prefix` checks that every byte is a digit and every prefix
  fits in 32 bits. It includes the empty prefix, whose value is zero.
- `valid_decimal_u32` also requires at least one digit.

The loop invariant relates the accumulator to this fold over the original
input. On each successful iteration, the proof establishes that the
multiplication and addition were exact. On failure, the offending prefix
proves the full input invalid, regardless of the unread suffix. In particular,
`"4294967296"` overflows at the addition and `"4294967300"` at the multiplication.

The proof uses the trusted Rust core interfaces for `str::as_bytes`,
`u8::is_ascii_digit`, `u32::checked_mul` and `u32::checked_add`. It requires
a shared view of the string and imposes no length bound.

Run from the repository root with the checked-in capture.

```sh
click verify --locked examples/rust-parse-u32/parse.click
```
