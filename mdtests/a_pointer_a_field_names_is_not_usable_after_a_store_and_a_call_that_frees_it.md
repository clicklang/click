# A pointer a field names is not usable after a store and a call that frees it

The caller knows `w` only by the field `q`. The store to `*z` leaves `b->p` alone, so
`end` frees the block that `w` points to.

```c filename=t.c
struct box { int *p; };
void end(struct box *b);
int f(struct box *b, int *w, int *z) {
    *z = 1;
    end(b);
    return w == 0;
}
```

```click
verifying "t.c";

resource held(o: struct box*) {
    field q: int32*;
    owns o->p;
    owns o->p[0..1];
    owns allocation(o->p, 4);
    fact o->p == q;
}

extern void end(struct box* b) {
    consumes h: held(b);
}

int32 f(struct box* b, int32* w, int32* z) {
    consumes h: held(b);
    owns z[0..1];
    requires h.q == w;
    ensures 0 == 0;
} by {
    step();
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
