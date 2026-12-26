# A `break` that writes a negative value does not keep a bound

The invariant `0 <= *p` holds where the guard is false. The `break` leaves with
`*p == -1`, so the bound does not hold after the loop.

```c filename=a_break_that_writes_a_negative_value_does_not_keep_a_bound.c
void f(int *p, int n) {
    while (n) {
        *p = -1;
        break;
    }
}
```

```click
verifying "a_break_that_writes_a_negative_value_does_not_keep_a_bound.c";

void f(int32* p, int32 n) {
    requires 0 <= *p;
    owns *p;
    ensures 0 <= *p;
} by {
    loop {
        decreases 1;
        invariant 0 <= *p;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
