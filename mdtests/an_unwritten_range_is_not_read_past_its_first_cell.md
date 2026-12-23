# An unwritten range is not read past its first cell

Every cell of `p[n..m]` is unwritten, not only the one at `n`.

```c filename=read.c
int f(int *p, int n, int m, int i) {
    return p[i];
}
```

```click
verifying "read.c";
int32 f(int32* p, int32 n, int32 m, int32 i) {
    requires 0 <= n and n <= i and i < m and m < 100;
    owns uninitialized(p[n..m]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
