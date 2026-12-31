# A block a call did not hide is not used after it

`take` says that the block at `x` is not the one in the box, so it is gone.

```c filename=t.c
struct box { int *p; };
void take(struct box *b, int *x);
int f(struct box *b, int *r) {
    take(b, r);
    return r == 0;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void take(struct box* b, int32* x) {
    owns bx(b);
    consumes x[0..1];
    consumes allocation(x, 4);
    ensures b->p != x;
}

int32 f(struct box* b, int32* r) {
    owns bx(b);
    consumes r[0..1];
    consumes allocation(r, 4);
}
```

```expect
fail: use of a pointer into a freed allocation
```
