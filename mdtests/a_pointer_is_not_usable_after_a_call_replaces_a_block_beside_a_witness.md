# A pointer is not usable after a call replaces a block beside a witness

`look` may free the item and store another one, since nothing says that it keeps `q`.

```c filename=t.c
struct item { int v; };
struct owner { struct item *p; unsigned long word; };
void look(struct owner *o);
int f(struct owner *a) {
    struct item *s = a->p;
    look(a);
    return s == 0;
}
```

```click
verifying "t.c";

resource held(o: struct owner*) {
    field q: struct item*;
    let t: struct item* where aligned(t, 8) and o->word == address(t) + (o->word & 1);
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p == q;
}

extern void look(struct owner* o) {
    owns h: held(o);
}

int32 f(struct owner* a) {
    owns h: held(a);
    ensures 0 == 0;
} by {
    let { q: q0, t: t0 } = unfold(h);
    step();
    step();
    let h = fold(held(a), { q: q0 });
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
