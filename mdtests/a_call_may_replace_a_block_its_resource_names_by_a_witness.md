# A call may replace a block its resource names by a witness

`op` may free the block and store another one. The resource names the block only by its
witness `q`, and `b->p == q` says that this is the block at `b->p`.

```c filename=t.c
struct box { int *p; };
void op(struct box *b);
int f(struct box *b) {
    int *x = b->p;
    op(b);
    return x == 0;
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
    fold(st(b));
    step(op);
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
