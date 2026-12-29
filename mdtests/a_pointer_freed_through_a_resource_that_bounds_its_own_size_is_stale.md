# A pointer freed through a resource that bounds its own size is stale

The size `n * 8` has a value only because the resource itself states
`n < 1000`. `drop` takes the resource, and with it the block, so the caller's
`q` may be freed and has no value to compare.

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
    fact 1 <= n;
    fact n < 1000;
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
