# A call frees a block in a nested resource that bounds its size

`out` has a field and owns `blk`, which has none. Only `blk` states that `n * 8`
is in range. The code that folded `out` had folded `blk`, so the size is known,
and the cell the caller keeps is outside the block.

```c filename=t.c
void drop(long *q, int n);
int f(int *p, long *q, int n) {
    drop(q, n);
    return p[0] == 0;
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

int32 f(int32* p, int64* q, int32 n) {
    owns p[0];
    consumes h: out(q, n);
    ensures 0 == 0;
} by {
    step(drop, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
