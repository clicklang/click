# A narrowed operation is bounded by its operands

A sum, difference or product of narrow values is an `int`, and storing it
narrows it again. When the exact result fits the narrow type, the stored value
is that result, so the bounds of the operands bound it.

`close()` proves this through `to_integer((x as int32 + 1) as uint8 as int32) ==
to_integer(x as int32 + 1)`. Both sides are `int32` values, so the proved fact is
kept as their `int32` comparison and not as an Integer one.

Compare `mdtests/a_uint8_loop_counter_ranks_as_a_promoted_int32.md`, which uses
the same step for a loop counter, and
`mdtests/a_narrowed_operation_does_not_get_a_bound_it_can_pass.md`.

```c filename=a_narrowed_operation_is_bounded_by_its_operands.c
unsigned char next(unsigned char x) { return x + 1; }
```

```click
verifying "a_narrowed_operation_is_bounded_by_its_operands.c";

theorem uint8_sum(x: uint8) {
    requires x < 4;
    ensures (x as int32 + 1) as uint8 <= 4 by close();
}

theorem int8_difference(x: int8) {
    requires 4 <= x and x <= 9;
    ensures (x as int32 - 1) as int8 <= 8 by close();
}

theorem uint16_product(x: uint16) {
    requires x <= 9;
    ensures (x as int32 * 2) as uint16 <= 18 by close();
}

theorem int16_lower_bound(x: int16) {
    requires 4 <= x and x <= 9;
    ensures 3 <= (x as int32 - 1) as int16 by close();
}

uint8 next(uint8 x) {
    requires x < 4;
    ensures result <= 4;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
