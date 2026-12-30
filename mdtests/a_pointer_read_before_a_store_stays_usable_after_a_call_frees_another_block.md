# A pointer read before a store stays usable after a call frees another block

`end` takes the box in `e`. The block that `t` points to is still held in `b`.

```c filename=t.c
struct item { int v; };
struct box { struct item *p; };
void end(struct box *b);
int f(struct box *b, struct box *e, int *z) {
    struct item *t = b->p;
    *z = 1;
    end(e);
    return t == 0;
}
```

```click
verifying "t.c";

resource held(o: struct box*) {
    owns o->p;
    owns o->p->v;
    owns allocation(o->p, 4);
}

extern void end(struct box* b) {
    consumes held(b);
}

int32 f(struct box* b, struct box* e, int32* z) {
    owns held(b);
    consumes held(e);
    owns z[0..1];
    ensures 0 == 0;
} by {
    unfold(held(b));
    step();
    step();
    fold(held(b));
    step();
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
