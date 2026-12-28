# An array element only one exit wrote is unwritten after the loop

Only the `break` writes `v[1]`. When `c` is 0 the loop ends at its guard, and
`v[1]` was never written, so the read after the loop is undefined.

```c filename=pick.c
int pick(int c) {
    _Bool v[2];
    v[0] = 1;
    int i = 0;
    while (i < 2) {
        if (c) { v[1] = 1; break; }
        i = i + 1;
    }
    int a = v[1];
    return a;
}
```

```click
verifying "pick.c";

int32 pick(int32 c) {
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
