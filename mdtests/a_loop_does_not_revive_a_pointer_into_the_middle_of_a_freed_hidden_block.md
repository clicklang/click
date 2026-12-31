# A loop does not revive a pointer into the middle of a freed hidden block

The loop runs between the free and the use.

```c filename=t.c
void ec(int *x);
int f(int *x) {
    int c = 0;
    int i = 0;
    ec(x);
    while (i < 3) {
        i = i + 1;
    }
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

resource c(x: int32*) {
    let q: int32* where q + 1 == x;
    owns allocation(q, 8);
    owns q[0..2];
}

extern void ec(int32* x) { consumes c(x); }

int32 f(int32* x) {
    consumes c(x);
    requires x != 0;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
