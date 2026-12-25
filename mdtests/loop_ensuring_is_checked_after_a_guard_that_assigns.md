# `loop ensuring` is checked after a guard that assigns

The guard's last test sets `r` to 2 and leaves, so the `ensuring` fact is false
after the loop.

```c filename=loop.c
int32 f(int32 n) {
    int32 i;
    int32 r;
    i = 0;
    r = 0;
    while (i < 3 && (r = i) < 2) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "loop.c";

int32 f(int32 n) {
    ensures 0 <= result and result <= 3;
} by {
    step_until(loop(0).entry);
    loop ensuring { fact r == 0; } {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
}
```

```expect
fail: `loop ensuring` did not establish fact `r == 0`
```
