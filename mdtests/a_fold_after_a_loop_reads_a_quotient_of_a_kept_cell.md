# A fold after a loop reads a quotient of a kept cell

The loop forgets what `p[1]` holds, not that it was written. A quotient of the
cell is then read as `tok(p[1])` would be, and the invariant names the value.

```c filename=q.c
int inside(int *p) {
    int i = 0;
    while (i < 3) {
        i = i + 1;
        p[0] = 5;
    }
    return 0;
}

int around(int *p) {
    int i = 0;
    while (i < 3) {
        i = i + 1;
        p[0] = 5;
    }
    return 0;
}
```

```click
verifying "q.c";

abstract resource tok(k: int32);

resource box(p: int32*) {
    owns *p;
    owns p[1..2];
    owns tok(p[1] / 2 + p[1] % 4);
}

int32 inside(int32* p) {
    owns box(p);
    ensures result == 0;
} by {
    step();
    step();
    with(box(p)) {
        loop {
            decreases 3 - i;
            invariant 0 <= i and i <= 3;
            invariant p[1] == old(p[1]);
        }
    }
    step_until(function.exit);
    close();
}

int32 around(int32* p) {
    owns box(p);
    ensures result == 0;
} by {
    step();
    step();
    unfold(box(p));
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant p[1] == old(p[1]);
    }
    fold(box(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
