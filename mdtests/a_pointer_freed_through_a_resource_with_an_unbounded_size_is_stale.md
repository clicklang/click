# A pointer freed through a resource with an unbounded size is stale

Nothing here says that `n * 8` is in range. The code that folded the resource
showed it, so the block's size is known. `drop` takes the resource, and with it
the block, so the caller's `q` may be freed and has no value to compare.

```c filename=t.c
void drop(long *q, int n);
int f(long *q, int n) {
    drop(q, n);
    return q == 0;
}
```

```click
verifying "t.c";

resource part(q: int64*, n: int32) {
    field v: int32;
    owns q[0..n];
    owns allocation(q, n * 8);
}

extern void drop(int64* q, int32 n) { consumes h: part(q, n); }

int32 f(int64* q, int32 n) {
    consumes h: part(q, n);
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
