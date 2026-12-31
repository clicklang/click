# A block is usable when the one hidden beside it may be new

`touch` keeps the block at `c->p` and may replace the one at `c->r`. After two
calls the block at `c->r` that the second one ends is not `y`: both calls show
that `y` came back.

```c filename=t.c
struct box { int *p; int *r; };
void touch(struct box *c);
int f(struct box *c) {
    int *y = 0;
    y = c->p;
    touch(c);
    touch(c);
    return y == 0;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    let s: int32* where b->r == s;
    owns *b;
    owns q[0..1];
    owns allocation(q, 4);
    owns s[0..1];
    owns allocation(s, 4);
}

extern void touch(struct box* c) {
    owns bx(c);
    ensures c->p == old(c->p);
}

int32 f(struct box* c) {
    owns bx(c);
    ensures 0 == 0;
} by {
    step();
    step();
    unfold(bx(c));
    step();
    fold(bx(c));
    step_until(function.exit);
}
```

```expect
pass
```
