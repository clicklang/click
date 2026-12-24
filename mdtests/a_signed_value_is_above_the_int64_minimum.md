# A machine value compared with a wide literal is compared exactly

An unsuffixed literal above the `int64` maximum states an Integer, so
`x > -9223372036854775808` reads `to_integer(x) > -9223372036854775808` for
every machine integer that does not hold the literal. A `uint64` holds it and
keeps the C comparison.

`a_signed_value_is_not_below_the_int64_minimum.md`,
`a_negative_value_is_not_above_a_wide_literal.md` and
`a_conditional_of_wide_literals_does_not_convert_a_value.md` are the refused
counterparts.

```c filename=five.c
long five(void) { return 5; }
```

```click
verifying "five.c";
int64 five() {
    ensures result > -9223372036854775808;
    ensures result < 9223372036854775808;
    ensures result > (if result == 5 { -9223372036854775808 } else { -9223372036854775808 });
}

theorem negative_below_wide_literal(x: int64) {
    requires x == -1;
    ensures x < 9223372036854775808 by { close(); }
}

theorem narrow_values(a: int8, b: uint32) {
    requires a == -1;
    requires b == 4294967295;
    ensures a > -9223372036854775808 by { close(); }
    ensures b < 9223372036854775808 by { close(); }
}

theorem minimum(x: int64) {
    requires x == -9223372036854775808;
    ensures x == -9223372036854775808i64 by { close(); }
}

theorem unsigned(x: uint64) {
    requires x == 9223372036854775809;
    ensures x > 9223372036854775808 by { close(); }
}
```

```expect
pass
```
