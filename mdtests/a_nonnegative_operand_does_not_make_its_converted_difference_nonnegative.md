# A nonnegative operand does not make its converted difference nonnegative

`0 <= x` does not bound `x - 5` below by zero, so `(unsigned long)(x - 5)`
is not `x - 5` for every such `x`: at `x == 0` it is `2^64 - 5`. The
conversion once took its value from `x`'s bound alone, so a test on it
proved `5 <= x`, the arm for `x < 5` was dropped, and the function verified
although `f(0)` returns 0.

`a_converted_difference_with_a_nonnegative_value_keeps_it.md` states the
bound that makes the claim true.

```c filename=a_nonnegative_operand_does_not_make_its_converted_difference_nonnegative.c
int f(int x) {
    if ((unsigned long)(x - 5) != 3ul) {
        if (x >= 5) {
            return 1;
        }
        return 0;
    }
    return 1;
}
```

```click
verifying "a_nonnegative_operand_does_not_make_its_converted_difference_nonnegative.c";

int32 f(int32 x) {
    requires 0 <= x;
    requires x <= 100;
    ensures result == 1;
}
```

```expect
fail: goal: 0 == 1
```
