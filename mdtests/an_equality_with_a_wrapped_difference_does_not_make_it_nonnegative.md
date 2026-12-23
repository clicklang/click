# An equality with a wrapped difference does not make it nonnegative

`(unsigned long)(x - 1)` is `2^64 - 1` when `x` is `0`, so `f(0)` returns 0
and the claim is false. An equality settles the sign of a converted difference
only when no negative difference converts to that word.

`an_equality_on_a_converted_difference_settles_its_sign.md` compares with
`3ul`, and verifies.

```c filename=an_equality_with_a_wrapped_difference_does_not_make_it_nonnegative.c
int f(int x) {
    if ((unsigned long)(x - 1) == 18446744073709551615ul) {
        if (x >= 1) {
            return 1;
        }
        return 0;
    }
    return 1;
}
```

```click
verifying "an_equality_with_a_wrapped_difference_does_not_make_it_nonnegative.c";

int32 f(int32 x) {
    requires 0 <= x;
    requires x <= 100;
    ensures result == 1;
}
```

```expect
fail: goal: 0 == 1
```
