# A pointer is not usable after a call when a case left owns nothing

`look` may free the item and leave the case `Empty`; the other two would own it.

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

spec enum Mode { Empty, One, Two }

resource item_at(p: struct item*) {
    field mode: Mode;
    match mode {
        Mode::Empty => { },
        Mode::One => {
            owns *p;
            owns allocation(p, 4);
        },
        Mode::Two => {
            owns *p;
            owns allocation(p, 4);
        },
    }
}

resource held(o: struct owner*) {
    field q: struct item*;
    field mode: Mode;
    owns *o;
    owns c: item_at(o->p);
    fact o->p == q;
    fact c.mode == mode;
}

extern void look(struct owner* o) {
    owns h: held(o);
    ensures h.q == old(h.q);
}

int32 f(struct owner* a) {
    owns h: held(a);
    requires h.mode == Mode::One;
    ensures 0 == 0;
} by {
    let { c: c0 } = unfold(h);
    step();
    step();
    let h = fold(held(a), { q: a->p, mode: c0.mode, c: c0 });
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
