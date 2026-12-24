# a measure coefficient wraps as the C product does

The three factors multiply to `2147483649` modulo 2^32, so `x` alternates
between `1` and `2147483649` and the loop never ends. Reading the product of
the factors as `0` would make `x` decrease to `0` on every pass and certify
`0 == 1`.

```c filename=c_decreases_measure_coefficient_wraps.c
int f(void) {
    unsigned x = 1u;
    while (x != 0u) {
        x = x * 2147483649u * 2147483649u * 2147483649u;
    }
    return 0;
}
```

```click
verifying "c_decreases_measure_coefficient_wraps.c";

int32 f() { ensures 0 == 1; } by {
    step_until(loop(0).entry);
    loop { decreases x; invariant x == 1u32 or x == 2147483649u32; }
    step_until(function.exit);
    have false by { close(); }
    close();
}
```

```expect
fail: `x` decreases at the back edge
```
