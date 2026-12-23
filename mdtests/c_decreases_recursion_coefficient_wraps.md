# a recursive argument's coefficient wraps as the C product does

The three factors multiply to `2147483649` modulo 2^32, so `f(1u)` calls
`f(2147483649u)`, which calls `f(1u)` again. Reading the product of the
factors as `0` would rank the call.

```c filename=c_decreases_recursion_coefficient_wraps.c
int f(unsigned x) {
    if (x == 0u) {
        return 0;
    }
    return f(x * 2147483649u * 2147483649u * 2147483649u);
}
```

```click
verifying "c_decreases_recursion_coefficient_wraps.c";

int32 f(uint32 x) {
    decreases x;
    ensures result == 0;
}
```

```expect
fail: `x` decreases at the recursive call
```
