# A narrowed operation does not get a bound it can pass

`x + 1` is 256 for the largest `uint8`, and storing it in a `uint8` gives 0. The
stored value is the exact sum only where that fits, so without a bound on `x`
nothing says that it is above `x`.

Compare `mdtests/a_narrowed_operation_is_bounded_by_its_operands.md`, where the
operands are bounded.

```c filename=a_narrowed_operation_does_not_get_a_bound_it_can_pass.c
void f(void) { }
```

```click
verifying "a_narrowed_operation_does_not_get_a_bound_it_can_pass.c";

theorem uint8_sum(x: uint8) {
    ensures to_integer(x) < to_integer((x as int32 + 1) as uint8) by close();
}
```

```expect
fail: could not establish
```
