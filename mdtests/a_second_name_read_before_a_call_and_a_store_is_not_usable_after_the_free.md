# A second name read before a call and a store is not usable after the free

`b->r` and `b->p` hold the same pointer, and neither `tick` nor the store to `*z`
changes the box. So `end` frees the block that `x` points to.

```c filename=t.c
struct box { int *p; int *r; };
void end(struct box *b);
void tick(int *z);
int f(struct box *b, int *z) {
    int *x = b->r;
    tick(z);
    *z = 2;
    end(b);
    return x == 0;
}
```

```click
verifying "t.c";

resource held(o: struct box*) {
    field q: int32*;
    owns *o;
    owns o->p[0..1];
    owns allocation(o->p, 4);
    fact o->p != 0;
    fact o->r == o->p;
}

extern void end(struct box* b) {
    consumes h: held(b);
}

extern void tick(int32* z) {
    owns z[0..1];
}

int32 f(struct box* b, int32* z) {
    consumes h: held(b);
    owns z[0..1];
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
