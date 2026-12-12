# An Integer match field does not mix with a C value

`Wide`'s variant carries an Integer, so the arm `x + 1u32` is Integer
arithmetic with a C value. A comparison over a `match` leaves its operand
types to the datatype schema, which types `x` as an Integer. Elaboration
then refuses the mix and names the C operand, rather than failing with an
internal error.

```click
spec enum Wide { Of(Integer), }

theorem an_integer_field_does_not_mix_with_a_c_value(n: Integer, w: Wide) {
    ensures (match w { Wide::Of(x) => x + 1u32, }) == n;
}
```

```expect
fail: `1u32` is a C value in a mathematical Integer expression
```
