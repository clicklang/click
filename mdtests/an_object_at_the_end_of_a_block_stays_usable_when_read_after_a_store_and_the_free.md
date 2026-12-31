# An object at the end of a block stays usable when read after a store and the free

The block ends where `w` starts. `b->r == w` speaks of the cell before the store to
`e`, which leaves it as it was, and `end` promises the same.

```c filename=t.c
struct box { long *p; long *r; int k; };
void end(struct box *b); void take(long *x);
int f(struct box *b, struct box *e, long *w) {
    int u = 0;
    e->k = 1;
    end(b);
    long *x = b->r;
    take(x);
    return u;
}
```

```click
verifying "t.c";
resource held(o: struct box*) { owns *o; owns o->p[0..1]; owns allocation(o->p, 8); fact o->p != 0; fact o->r == o->p + 1; }
extern void end(struct box* b) { consumes held(b); produces *b; ensures b->r == old(b->r); ensures b->p == old(b->p); }
extern void take(int64* x) { ensures 0 == 0; }
int32 f(struct box* b, struct box* e, int64* w) { consumes held(b); owns *e; owns w[0..2]; requires b->r == w; produces *b; ensures 0 == 0; }
```

```expect
pass
```
