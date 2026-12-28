# a block is not usable after a call stores the other one it took

`put` takes two blocks and gives back one, which `ensures *o == y` says is `y`.
They were separate, so the one at `x` did not come back.

```c filename=t.c
void drop(int *x);
void put(int **o, int *x, int *y);
int f(int **a, int *p, int *q) {
    int u;
    put(a, p, q);
    u = p == 0;
    drop(a[0]);
    return u;
}
```

```click
verifying "t.c";
extern void drop(int32* x) { requires x != 0; consumes x[0..2]; consumes allocation(x, 8); }
extern void put(int32** o, int32* x, int32* y) { owns *o; consumes x[0..2]; consumes allocation(x, 8); requires x != 0; consumes y[0..2]; consumes allocation(y, 8); requires y != 0; ensures *o == y; produces (*o)[0..2]; produces allocation(*o, 8); }
int32 f(int32** a, int32* p, int32* q) { owns *a; consumes p[0..2]; consumes allocation(p, 8); requires p != 0; consumes q[0..2]; consumes allocation(q, 8); requires q != 0;  ensures 0 == 0; }
```

```expect
fail: use of a pointer into a freed allocation
```
