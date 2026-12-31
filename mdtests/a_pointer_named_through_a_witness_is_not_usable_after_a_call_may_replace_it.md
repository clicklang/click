# A pointer named through a witness is not usable after a call may replace it

The body says what `q` is only through `t`, and `t` only through the cell `o->p`.

```c filename=t.c
struct item { int v; };
struct owner { struct item *p; unsigned long word; };
void end(struct owner *o);
int f(struct owner *a, int *e, struct item *w) {
    e[0] = 1;
    end(a);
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

extern void end(struct owner* o) {
    owns h: held(o);
}

int32 f(struct owner* a, int32* e, struct item* w) {
    owns h: held(a);
    requires h.q == w;
    owns e[0..1];
    ensures 0 == 0;
} by {
    step();
    step(end, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
