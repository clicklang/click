# A comparison of literals above the `int64` range is exact

Unsuffixed literals with no machine operand beside them are Integers, also
where C would type the largest `uint64` and convert the others to it. So the
sum below does not wrap and `-1` stays below every positive literal, under
`old` and in the branches of an `if` too.

`a_comparison_of_wide_literals_does_not_wrap.md` and
`a_negative_literal_is_not_a_wide_literal.md` are the refused counterparts.

```click
theorem wide_literals_are_exact(x: uint32) {
    ensures 18446744073709551615 + 1 == 18446744073709551616 by { close(); }
    ensures (0 - 1) < 18446744073709551615 by { close(); }
    ensures 18446744073709551615 != -1 by { close(); }
    ensures old(9223372036854775808) > -1 by { close(); }
    ensures (if x == 0 { 9223372036854775808 } else { 9223372036854775809 }) > -1 by { close(); }
}

theorem a_machine_context_still_wraps() {
    ensures (18446744073709551615 + 1 : uint64) == 0 by { close(); }
}
```

```expect
pass
```
