# A pointer read before stores and calls that promise it is not usable after the free

Each `keep` promises to leave `b->p` as it was and each store is to another
struct, so `x` still points to the block that `sw` may replace.

```c filename=t.c
struct o { int *p; int *r; int k; };
void sw(struct o *b);
void keep(struct o *b);
int f(struct o *b, struct o *e) {
    int *x = b->p;
    e->k = 1;
    keep(b);
    e->k = 1;
    keep(b);
    sw(b);
    int u = x == 0;
    return 0;
}
```

```click
verifying "t.c";

resource held(o: struct o*) {
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p != 0;
}

extern void sw(struct o* b) {
    owns held(b);
}

extern void keep(struct o* b) {
    owns held(b);
    ensures b->p == old(b->p);
}

int32 f(struct o* b, struct o* e) {
    owns held(b);
    owns *e;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
