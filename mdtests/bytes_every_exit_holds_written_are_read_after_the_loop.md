# Bytes every exit holds written are read after the loop

`v[1]` and `v[c]` are written before the loop, so they hold a written value at
both exits though only the `break` writes them again. `*x` is written after the
loop, whichever exit was taken.

```c filename=pick.c
int pick(int *x, int c, int d) {
    int v[2];
    v[0] = 3;
    v[1] = 4;
    int i = 0;
    while (i < 2) {
        if (d == 1) { v[1] = 5; *x = 1; break; }
        if (d == 2) { v[c] = 6; break; }
        i = i + 1;
    }
    *x = 7;
    return v[1] == v[c];
}
```

```click
verifying "pick.c";

int32 pick(int32* x, int32 c, int32 d) {
    requires 0 <= c and c < 2;
    consumes uninitialized(x[0..1]);
    produces x[0..1];
    ensures x[0] == 7;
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
pass
```
