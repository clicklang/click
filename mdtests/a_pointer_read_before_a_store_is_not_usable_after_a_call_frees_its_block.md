# A pointer read before a store is not usable after a call frees its block

The store to `*z` leaves `b->p` alone, since the caller held the box beside `z`
until the call took it. So `end` frees the block that `t` points to.

```c filename=t.c
struct item { int v; };
struct box { struct item *p; };
void end(struct box *b);
int f(struct box *b, int *z) {
    struct item *t = b->p;
    *z = 1;
    end(b);
    return t == 0;
}
```

```click
verifying "t.c";

resource held(o: struct box*) {
    owns o->p;
    owns o->p->v;
    owns allocation(o->p, 4);
}

extern void end(struct box* b) {
    consumes held(b);
}

int32 f(struct box* b, int32* z) {
    consumes held(b);
    owns z[0..1];
    ensures 0 == 0;
} by {
    unfold(held(b));
    step();
    step();
    fold(held(b));
    step();
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
