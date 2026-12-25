# `loop ensuring` is checked after a `do` loop with a `break`

The `break` leaves with `r == 7`, so the `ensuring` fact is false on that exit.

```c filename=loop.c
int32 f(int32 n) {
    int32 i;
    int32 r;
    i = 0;
    r = 0;
    do {
        r = 7;
        if (n == 1) { break; }
        r = 0;
        i = i + 1;
    } while (i < 3);
    return i;
}
```

```click
verifying "loop.c";

int32 f(int32 n) {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop ensuring { fact r == 0; } {
        invariant 0 <= i and i < 3;
        decreases 3 - i;
    }
}
```

```expect
fail: `loop ensuring` did not establish fact `r == 0`
```
