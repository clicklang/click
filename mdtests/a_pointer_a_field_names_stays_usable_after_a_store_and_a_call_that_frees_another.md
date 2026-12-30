# A pointer a field names stays usable after a store and a call that frees another

`end` takes the box in `e`. The block that `w` points to is still held in `b`.

```c filename=t.c
struct box { int *p; };
void end(struct box *b);
int f(struct box *b, struct box *e, int *w, int *z) {
    *z = 1;
    end(e);
    return w == 0;
}
```

```click
verifying "t.c";

resource held(o: struct box*) {
    field q: int32*;
    owns o->p;
    owns o->p[0..1];
    owns allocation(o->p, 4);
    fact o->p == q;
}

extern void end(struct box* b) {
    consumes h: held(b);
}

int32 f(struct box* b, struct box* e, int32* w, int32* z) {
    owns h: held(b);
    consumes k: held(e);
    owns z[0..1];
    requires h.q == w;
    ensures 0 == 0;
} by {
    step();
    step(end, { h: k });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
