# An element read after a call is compared only when it is shown to be live

Nothing in the contract says what the elements of `a` point to, so `a[i]` may
be a pointer to a block that was freed before the call to `f`. Keeping `a`
across `renew` doesn't show that `a[i]` is live.

```c filename=t.c
void renew(int **b);
int f(int **b, int **a, int *q) {
    renew(b);
    int i = 0;
    int s = 0;
    while (i < 4) {
        if (a[i] == q) {
            s = 1;
        }
        i = i + 1;
    }
    return s;
}
```

```click
verifying "t.c";

resource slot(b: int32**) {
    owns *b;
    owns (*b)[0..1];
    owns allocation(*b, 4);
}

extern void renew(int32** b) {
    owns slot(b);
}

int32 f(int32** b, int32** a, int32* q) {
    owns slot(b);
    owns a[0..4];
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 4;
        invariant s == 0 or s == 1;
        decreases 4 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
