# A folded resource unwrites bytes an equality names by an index

The call is lent the bytes at `p + 4` in a resource that says they may be unwritten. They
were written under the name `x`.

```c filename=t.c
void lend(int *q);
int f(int *p, int *x, int j) { lend(p + 4); return p[j]; }
```

```click
resource slot(q: int32*) { owns uninitialized(q[0..2]); }
verifying "t.c";
extern void lend(int32* q) { owns slot(q); }
int32 f(int32* p, int32* x, int32 j) {
    requires j == 4;
    requires x == p + j;
    consumes x[0..2];
    produces uninitialized(x[0..2]);
} by {
    fold(slot(p + 4));
    step();
    unfold(slot(p + 4));
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
