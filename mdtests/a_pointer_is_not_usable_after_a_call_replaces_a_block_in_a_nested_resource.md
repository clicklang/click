# A pointer is not usable after a call replaces a block in a nested resource

`look` may free the item and store another one, since nothing says that it keeps `q`.

```c filename=t.c
struct item { int v; };
struct owner { struct item *p; int k; };
void look(struct owner *o);
int f(struct owner *a) {
    struct item *s = a->p;
    look(a);
    return s == 0;
}
```

```click
verifying "t.c";

resource inner(o: struct owner*) {
    field q: struct item*;
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p == q;
}

resource held(o: struct owner*) {
    field q: struct item*;
    owns c: inner(o);
    fact c.q == q;
}

extern void look(struct owner* o) {
    owns h: held(o);
}

int32 f(struct owner* a) {
    owns h: held(a);
    ensures 0 == 0;
} by {
    let { c: c0 } = unfold(h);
    let {} = unfold(c0);
    step();
    step();
    let c1 = fold(inner(a), { q: a->p });
    let h = fold(held(a), { q: a->p, c: c1 });
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
