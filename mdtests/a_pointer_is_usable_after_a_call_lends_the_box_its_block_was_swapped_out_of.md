# A pointer is usable after a call lends the box its block was swapped out of

The block at `x` is in `e` after the swap, and only `b` is lent.

```c filename=t.c
struct box { int *p; };
void look(struct box *b);
int f(struct box *b, struct box *e) {
    int *x = b->p;
    int *t = b->p;
    b->p = e->p;
    e->p = t;
    look(b);
    return x == 0;
}
```

```click
verifying "t.c";

resource cell(x: int32*) {
    owns x[0..1];
    owns allocation(x, 4);
}

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns cell(q);
}

extern void look(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b, struct box* e) {
    owns bx(b);
    owns bx(e);
} by {
    unfold(bx(b));
    unfold(bx(e));
    step();
    step();
    step();
    step();
    step();
    step();
    fold(bx(b));
    fold(bx(e));
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
