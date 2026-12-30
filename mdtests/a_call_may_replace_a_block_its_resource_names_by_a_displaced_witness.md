# A call may replace a block its resource names by a displaced witness

`b->p` points one element into the block at `q`, and the clause states more than that.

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
    let q: int32* where b->p == q + 1 and q != 0;
    owns b->p;
    owns q[0..2];
    owns allocation(q, 8);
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
