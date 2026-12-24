# An equality on a converted difference settles its sign

A negative `x - 1` converts to a word near `2^64`, so
`(unsigned long)(x - 1) == 3ul` holds only when `x - 1` is `3`. The equality
decides the sign, and `x >= 4` follows without a stated bound `1 <= x`.

`an_equality_with_a_wrapped_difference_does_not_make_it_nonnegative.md`
compares with the word a negative difference converts to, and is refused.

```c filename=an_equality_on_a_converted_difference_settles_its_sign.c
int f(int x) {
    if ((unsigned long)(x - 1) == 3ul) {
        if (x >= 4) {
            return 1;
        }
        return 0;
    }
    return 1;
}
```

```click
verifying "an_equality_on_a_converted_difference_settles_its_sign.c";

int32 f(int32 x) {
    requires 0 <= x;
    requires x <= 100;
    ensures result == 1;
}
```

```expect
pass
```
