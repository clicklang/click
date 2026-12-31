# A pointer is not used after a loop lends the box its block was swapped into

The block at `x` is in `e` after the swap, and `look` may free it.

```c filename=t.c
struct box { int *p; };
void look(struct box *b);
int f(struct box *b, struct box *e) {
    int *x = b->p;
    int *t = b->p;
    b->p = e->p;
    e->p = t;
    int i = 0;
    while (i < 2) {
        look(e);
        i = i + 1;
    }
    return x == 0;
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
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        owns bx(e);
        maintain by {
            step();
            step_until(loop.back_edge);
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
