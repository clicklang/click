# A pointer in a handed-back resource that moves keeps no earlier place

`give` hands back `node(a->b)` and may change `a->b` first. Here `a->b`
comes back as `c`, so the resource holds `c->r`, which now names `y`.

```c filename=run.c
struct n { int *r; };
struct h { struct n *b; };
void hide(struct h *a, struct n *c, int *y);
void give(struct h *a, struct n *c, int *y);
int f(void) {
    int x = 1, y = 2;
    struct n o, c;
    struct h a;
    a.b = &o; c.r = &x;
    hide(&a, &c, &y);
    give(&a, &c, &y);
    return y;
}
```

```click
verifying "run.c";

abstract resource hidden();

resource node(b: struct n*) {
    owns b->r;
}

extern void hide(struct h* a, struct n* c, int32* y) {
    consumes a->b;
    consumes c->r;
    consumes *y;
    produces hidden();
    ensures a->b == old(a->b);
    ensures c->r == old(c->r);
    ensures *y == old(*y);
}

extern void give(struct h* a, struct n* c, int32* y) {
    consumes hidden();
    produces a->b;
    produces node(a->b);
    produces c->r[0..1];
    ensures a->b == c;
    ensures c->r == y;
    ensures c->r[0] == 9;
}

int32 f() {
    ensures result == 2;
} by {
    step_until(call(give, 0).entry);
    step();
    have a.b == &c by { close(); }
    have c.r == &y by { close(); }
    unfold(node(a.b));
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 2` failed
```
