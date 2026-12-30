# A pointer freed through a nested resource that bounds its size is stale

`out` has a field and owns `blk`, which has none. Only `blk` states that `n * 8`
is in range. `drop` takes `out`, and with it the block, so the caller's `q` may
be freed and has no value to compare.

```c filename=t.c
void drop(long *q, int n);
int f(long *q, int n) {
    drop(q, n);
    return q == 0;
}
```

```click
verifying "t.c";

resource blk(q: int64*, n: int32) {
    fact 1 <= n;
    fact n <= 100;
    owns q[0..n];
    owns allocation(q, n * 8);
}

resource out(q: int64*, n: int32) {
    field z: int32;
    owns blk(q, n);
}

extern void drop(int64* q, int32 n) { consumes h: out(q, n); }

int32 f(int64* q, int32 n) {
    consumes h: out(q, n);
    ensures 0 == 0;
} by {
    step(drop, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
