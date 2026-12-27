# A function pointer named like a harmless function may renew a box

The loop calls `renew` through a local named `tick`. The contract of the
function `tick`, which returns no block, says nothing about that call.

```c filename=t.c
struct box { int *p; };
int renew(struct box *b);
int tick(struct box *b);
int f(struct box *b) {
    int *q;
    int d;
    int i;
    int z;
    int (*tick)(struct box *) = renew;
    q = b->p;
    i = 0;
    while (i < 2) {
        z = tick(b);
        i = i + 1;
    }
    d = q == b->p;
    return d;
}
```

```click
verifying "t.c";

abstract resource cell(p: int32*);

resource bx(b: struct box*) {
    owns b->p;
    owns cell(b->p);
}

extern int32 renew(struct box* b) {
    owns bx(b);
}

extern int32 tick(struct box* b) {
    ensures 0 == 0;
}

int32 f(struct box* b) {
    owns bx(b);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    unfold(bx(b));
    step();
    fold(bx(b));
    step_until(loop(0).entry);
    loop {
        owns bx(b);
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
