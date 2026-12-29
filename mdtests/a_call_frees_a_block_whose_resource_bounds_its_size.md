# A call frees a block whose resource bounds its size

The size `n * 8` has a value only because the resource itself states
`n < 1000`. `drop` is given the whole block, and the cell the caller keeps is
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
    fact 1 <= n;
    fact n < 1000;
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
