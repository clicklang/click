# A pointer stays usable after a call that keeps the case of the resource that owns its block

Two inner resources are at the same pointer. The second owns the item, and `look`
keeps its case.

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

spec enum Mode { Empty, Full }

resource item_at(p: struct item*) {
    field mode: Mode;
    match mode {
        Mode::Empty => { },
        Mode::Full => {
            owns *p;
            owns allocation(p, 4);
        },
    }
}

resource held(o: struct owner*) {
    field q: struct item*;
    field first: Mode;
    field second: Mode;
    owns *o;
    owns c: item_at(o->p);
    owns d: item_at(o->p);
    fact o->p == q;
    fact c.mode == first;
    fact d.mode == second;
}

extern void look(struct owner* o) {
    owns h: held(o);
    ensures h.q == old(h.q);
    ensures h.second == old(h.second);
}

int32 f(struct owner* a) {
    owns h: held(a);
    requires h.first == Mode::Empty;
    requires h.second == Mode::Full;
    ensures 0 == 0;
} by {
    let { c: c0, d: d0 } = unfold(h);
    step();
    step();
    let h = fold(held(a), { q: a->p, first: c0.mode, second: d0.mode, c: c0, d: d0 });
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
