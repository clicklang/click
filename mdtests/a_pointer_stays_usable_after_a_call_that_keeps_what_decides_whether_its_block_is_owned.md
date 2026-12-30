# A pointer stays usable after a call that keeps what decides whether its block is owned

The caller does not know whether `o->full` is set, but `look` keeps it, so the
resource owns the item after the call if it did before.

```c filename=t.c
struct item { int v; };
struct owner { struct item *p; int full; };
void look(struct owner *o);
int f(struct owner *a) {
    struct item *s = a->p;
    look(a);
    return s == 0;
}
```

```click
verifying "t.c";

resource item_if(p: struct item*, full: int32) {
    if full != 0 {
        owns *p;
        owns allocation(p, 4);
    }
}

resource held(o: struct owner*) {
    field q: struct item*;
    field full: int32;
    owns *o;
    owns item_if(o->p, o->full);
    fact o->p == q;
    fact o->full == full;
}

extern void look(struct owner* o) {
    owns h: held(o);
    ensures h.q == old(h.q);
    ensures h.full == old(h.full);
}

int32 f(struct owner* a) {
    owns h: held(a);
    ensures 0 == 0;
} by {
    unfold(h);
    step();
    step();
    let h = fold(held(a), { q: a->p, full: a->full });
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
