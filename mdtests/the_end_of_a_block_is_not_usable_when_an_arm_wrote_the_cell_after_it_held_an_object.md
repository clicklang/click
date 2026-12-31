# The end of a block is not usable when an arm wrote the cell after it held an object

Each arm of the `if` lets a call write `b->r`, so what it held before does not count.

```c filename=t.c
struct box { long *p; long *r; int k; };
void end(struct box *b); void take(long *x); void set(struct box *b);
int f(struct box *b, struct box *e, long *w, int c) {
    int u = 0;
    if (c) { set(b); } else { set(b); }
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
extern void set(struct box* b) { owns *b; ensures b->p == old(b->p); ensures b->r == b->p + 1; }
extern void end(struct box* b) { consumes held(b); produces *b; ensures b->r == old(b->r); ensures b->p == old(b->p); }
extern void take(int64* x) { ensures 0 == 0; }
int32 f(struct box* b, struct box* e, int64* w, int32 c) { owns *b; consumes b->p[0..1]; consumes allocation(b->p, 8); requires b->p != 0; owns *e; owns w[0..2]; requires b->r == w; ensures 0 == 0; } by { step(); if c != 0 { step(); step(); step(); fold(held(b)); step(); step_until(function.exit); close(); } else { step(); step(); step(); fold(held(b)); step(); step_until(function.exit); close(); } }
```

```expect
fail: use of a pointer into a freed allocation
```
