# A pointer freed through a resource named by an equal pointer is stale

The caller holds `h` as `blk(p)` and passes `q`, which equals `p`. `renew` takes
that block and returns another one, so both `p` and `q` have no value to
compare. `result != x` is stated about `q`, and the block is owned under `p`.

```c filename=t.c
int *renew(int *x);
void drop(int *x);
int f(int *p, int *q) {
    int *n = renew(q);
    int u = p == 0;
    drop(n);
    return u;
}
```

```click
verifying "t.c";

resource blk(p: int32*) {
    field m: int32;
    owns p[0..4];
    owns allocation(p, 16);
    fact p != 0;
}

extern int32* renew(int32* x) {
    consumes hx: blk(x);
    produces hr: blk(result);
    ensures result != x;
}

extern void drop(int32* x) { consumes hx: blk(x); }

int32 f(int32* p, int32* q) {
    consumes h: blk(p);
    requires q == p;
    ensures 0 == 0;
} by {
    step();
    let { hr: g } = step(renew, { hx: h });
    step();
    step();
    step();
    step(drop, { hx: g });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
