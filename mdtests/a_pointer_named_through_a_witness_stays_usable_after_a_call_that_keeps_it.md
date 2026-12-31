# A pointer named through a witness stays usable after a call that keeps it

`look` keeps `q`, which the body ties to the block through `t`.

```c filename=t.c
struct item { int v; };
struct owner { struct item *p; unsigned long word; };
void look(struct owner *o);
int f(struct owner *a, int *e, struct item *w) {
    look(a);
    return w == 0;
}
```

```click
verifying "t.c";

resource held(o: struct owner*) {
    field q: struct item*;
    let t: struct item* where address(o->p) == address(t);
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact t == q;
}

extern void look(struct owner* o) {
    owns h: held(o);
    ensures h.q == old(h.q);
}

int32 f(struct owner* a, int32* e, struct item* w) {
    owns h: held(a);
    requires h.q == w;
    owns e[0..1];
    ensures 0 == 0;
} by {
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
