# a measure whose wrapped coefficient is one decreases

The two factors multiply to `1` modulo 2^32, so each pass stores `x - 1` and
the loop ends.

```c filename=c_decreases_measure_coefficient_wraps_to_a_descent.c
int f(unsigned x) {
    while (x != 0u) {
        x = (x - 1u) * 2147483647u * 2147483647u;
    }
    return 0;
}
```

```click
verifying "c_decreases_measure_coefficient_wraps_to_a_descent.c";

int32 f(uint32 x) { ensures result == 0; } by {
    step_until(loop(0).entry);
    loop { decreases x; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
