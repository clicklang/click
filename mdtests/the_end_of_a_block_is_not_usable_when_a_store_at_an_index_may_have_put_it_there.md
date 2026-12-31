# The end of a block is not usable when a store at an index may have put it there

`a[0] == w` speaks of the cell before the store to `a[c]`. If `c` is 0, the store
replaced the pointer to the live object by one to the end of the block.

```c filename=t.c
void end(long *p, long **a);
void take(long *x);
int f(long *p, long **a, long *w, long *q, int c) {
    int u = 0;
    a[c] = q;
    end(p, a);
    long *x = a[0];
    take(x);
    return u;
}
```

```click
verifying "t.c";

resource held(p: int64*, a: int64**) {
    owns p[0..1];
    owns allocation(p, 8);
    owns a[0..4];
    fact p != 0;
    fact a[0] == p + 1;
}

extern void end(int64* p, int64** a) {
    consumes held(p, a);
    produces a[0..4];
    ensures a[0] == old(a[0]);
}

extern void take(int64* x) {
    ensures 0 == 0;
}

int32 f(int64* p, int64** a, int64* w, int64* q, int32 c) {
    consumes p[0..1];
    consumes allocation(p, 8);
    owns a[0..4];
    owns w[0..2];
    requires p != 0;
    requires a[0] == w;
    requires 0 <= c and c < 4;
    requires c != 0 implies a[0] == p + 1;
    requires q == p + 1;
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    have a[0] == p + 1 by {
        if c == 0 {
            close();
        } else {
            close();
        }
    }
    fold(held(p, a));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
