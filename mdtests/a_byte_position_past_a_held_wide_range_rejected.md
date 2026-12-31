# A byte position past the end of a held range is not shown

`views y[0..n]` holds `n * 4` bytes, and `j` may be one more than that.

```c filename=run.c
int f(int *y, unsigned long n, unsigned long j) {
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32* y, uint64 n, uint64 j) {
    views y[0..n];
    requires 1 <= n and n <= 100 and j <= n * 4 + 1;
    ensures defined((y as (uint8*)) + j);
}
```

```expect
fail: defined((y as (uint8 *) + j))
```
