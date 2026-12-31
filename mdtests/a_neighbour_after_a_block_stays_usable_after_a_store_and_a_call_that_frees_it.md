# A neighbour after a block stays usable after a store and a call that frees it

The resource says that its block ends where the caller's `w[0..1]` starts. What the
caller holds there shows that the pointer is to that object, not to the end of the
freed block.

```c filename=t.c
struct box { int *p; int *r; int k; };
void end(struct box *b);
int f(struct box *b, struct box *e, int *w) {
    int *x = b->r;
    e->k = 1;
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
    fact o->p + 1 == o->r;
}

extern void end(struct box* b) {
    consumes h: held(b);
    produces *b;
}

int32 f(struct box* b, struct box* e, int32* w) {
    consumes h: held(b);
    owns *e;
    owns w[0..1];
    requires b->r == w;
    produces *b;
    ensures 0 == 0;
}
```

```expect
pass
```
