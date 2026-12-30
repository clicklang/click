# A pointer a call returned stays usable after another that keeps its block

The caller knows `s` only as the field `h.q`, which `look` keeps.

```c filename=t.c
struct item { int v; };
struct owner { struct item *p; int k; };
struct item *get(struct owner *o);
void look(struct owner *o);
int f(struct owner *a) {
    struct item *s = get(a);
    look(a);
    return s == 0;
}
```

```click
verifying "t.c";

resource held(o: struct owner*) {
    field q: struct item*;
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p == q;
}

extern struct item* get(struct owner* o) {
    owns h: held(o);
    ensures h.q == old(h.q);
    ensures result == h.q;
}

extern void look(struct owner* o) {
    owns h: held(o);
    ensures h.q == old(h.q);
}

int32 f(struct owner* a) {
    owns h: held(a);
    ensures 0 == 0;
} by {
    step();
    step(get, { h: h });
    step();
    step(look, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
