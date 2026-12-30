# A witness block owned through its cell survives a call that may replace it

The resource names its allocation by the cell `b->p`, not by `q - 1`, so it can be read
after the call.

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
    let q: int32* where b->p == q - 1;
    owns b->p;
    owns b->p[0..2];
    owns allocation(b->p, 8);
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
