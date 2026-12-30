# A pointer is not usable after a loop replaces a block in a nested resource

A pass may free the item and store another one, since nothing says that it keeps `q`.

```c filename=t.c
struct item { int v; };
struct owner { struct item *p; int k; };
void look(struct owner *o);
int f(struct owner *a, int k) {
    struct item *s = a->p;
    int i = 0;
    while (i < k) {
        look(a);
        i = i + 1;
    }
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

int32 f(struct owner* a, int32 k) {
    owns h: held(a);
    ensures 0 == 0;
} by {
    let { c: c0 } = unfold(h);
    let {} = unfold(c0);
    step();
    step();
    let c1 = fold(inner(a), { q: a->p });
    let h = fold(held(a), { q: a->p, c: c1 });
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns h: held(a);
        maintain by {
            step_until(call(look, 0).entry);
            step(look, { h: h });
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
