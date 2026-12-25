# A converted difference with a nonnegative value keeps it

`5 <= x` makes `x - 5` nonnegative, so `(unsigned long)(x - 5)` has the
value of `x - 5`, and `x != 8` follows from a test on it.

`a_nonnegative_operand_does_not_make_its_converted_difference_nonnegative.md`
has only `0 <= x`, and is refused.

```c filename=a_converted_difference_with_a_nonnegative_value_keeps_it.c
int f(int x) {
    if ((unsigned long)(x - 5) != 3ul) {
        if (x != 8) {
            return 1;
        }
        return 0;
    }
    return 1;
}
```

```click
verifying "a_converted_difference_with_a_nonnegative_value_keeps_it.c";

int32 f(int32 x) {
    requires 5 <= x;
    requires x <= 100;
    ensures result == 1;
}
```

```expect
pass
```
