# A witness block owned at an offset survives a call that may replace it

The clause names the block by `q - 1`. After the call `q` is a new pointer, so the
block that may have been freed is not the one that `st(b)` now owns.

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
    owns allocation(q - 1, 8);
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
