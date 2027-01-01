# A pointer read before a loop is not usable after a call may replace its block

The loop may not run at all, so `b[0]` may still be `x` when `renew` is called.

```c filename=t.c
void renew(int **b);
int f(int **b, int *w, int n) {
    int *x = b[0];
    int i = 0;
    while (i < n) {
        w[0] = 1;
        i = i + 1;
    }
    renew(b);
    return x == w;
}
```

```click
verifying "t.c";

resource boxed(b: int32**) {
    owns b[0..1];
    owns b[0][0..1];
    owns allocation(b[0], 4);
}

extern void renew(int32** b) { owns boxed(b); }

int32 f(int32** b, int32* w, int32 n) {
    owns boxed(b);
    owns w[0..1];
    requires 0 <= n;
    ensures 0 == 0;
} by {
    unfold(boxed(b));
    step();
    step();
    fold(boxed(b));
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
