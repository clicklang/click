# A pointer is not usable after a call that does not keep the case of a nested resource

`look` keeps the cell but may free the item and leave the case `Empty`.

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

resource inner(o: struct owner*) {
    field q: struct item*;
    field mode: Mode;
    match mode {
        Mode::Empty => {
            owns *o;
            fact o->p == q;
        },
        Mode::Full => {
            owns *o;
            owns *(o->p);
            owns allocation(o->p, 4);
            fact o->p == q;
        },
    }
}

resource held(o: struct owner*) {
    field q: struct item*;
    field mode: Mode;
    owns c: inner(o);
    fact c.q == q;
    fact c.mode == mode;
}

extern void look(struct owner* o) {
    owns h: held(o);
    ensures h.q == old(h.q);
}

int32 f(struct owner* a) {
    owns h: held(a);
    requires h.mode == Mode::Full;
    ensures 0 == 0;
} by {
    let { c: c0 } = unfold(h);
    let {} = unfold(c0);
    step();
    step();
    let c1 = fold(inner(a), { q: a->p, mode: Mode::Full });
    let h = fold(held(a), { q: a->p, mode: Mode::Full, c: c1 });
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
