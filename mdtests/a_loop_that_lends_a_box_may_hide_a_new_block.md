# A loop that lends a box may hide a new block

The loop also gives `bx(b)` to `renew`, which may replace what `b->p` points to.

```c filename=t.c
struct box { int *p; };
void tick(void);
void renew(struct box *b);
int f(struct box *b) {
    int *q;
    int d;
    int i;
    q = b->p;
    i = 0;
    while (i < 2) {
        tick();
        renew(b);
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

abstract resource token(n: int32);

extern void tick() {
    owns token(0);
}

extern void renew(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b) {
    owns bx(b);
    owns token(0);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    unfold(bx(b));
    step();
    fold(bx(b));
    step_until(loop(0).entry);
    loop {
        owns token(0);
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
