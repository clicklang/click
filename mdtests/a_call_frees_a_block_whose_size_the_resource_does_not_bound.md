# A call frees a block whose size the resource does not bound

Nothing here says that `n * 8` is in range. The code that folded the resource
showed it. `drop` is given the whole block, and the cell the caller keeps is
outside it.

```c filename=t.c
void drop(long *q, int n);
int f(int *p, long *q, int n) {
    drop(q, n);
    return p[0] == 0;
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

int32 f(int32* p, int64* q, int32 n) {
    owns p[0];
    consumes h: part(q, n);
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
