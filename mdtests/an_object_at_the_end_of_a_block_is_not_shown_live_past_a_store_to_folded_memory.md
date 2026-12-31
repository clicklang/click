# An object at the end of a block is not shown live past a store to folded memory

The store to `c->k` left `b->r` alone, but where `b->r` is read, only the folded
`other(c)` says that the two are apart. It is not opened for this, so the pointer to
the live object is refused. Unfolded there, it is accepted.

```c filename=t.c
struct box { long *p; long *r; int k; };
void end(struct box *b); void take(long *x);
int f(struct box *b, struct box *c, long *w) {
    int u = 0;
    c->k = 1;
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
resource other(o: struct box*) { owns *o; }
int32 f(struct box* b, struct box* c, int64* w) { consumes held(b); owns other(c); owns w[0..2]; requires b->r == w; produces *b; ensures 0 == 0; } by { unfold(other(c)); step(); step(); step(); fold(other(c)); step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
