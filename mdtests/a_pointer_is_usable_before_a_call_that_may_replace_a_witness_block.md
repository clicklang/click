# A pointer is usable before a call that may replace a witness block

The comparison comes before the call, while the block is live.

```c filename=t.c
struct box { int *p; };
void op(struct box *b);
int f(struct box *b) {
    int *x = b->p;
    int u = x == 0;
    op(b);
    return u;
}
```

```click
verifying "t.c";

resource st(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void op(struct box* b) {
    owns st(b);
}

int32 f(struct box* b) {
    owns st(b);
    ensures 0 == 0;
} by {
    let { q: q0 } = unfold(st(b));
    step();
    step();
    step();
    step();
    fold(st(b));
    step(op);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
