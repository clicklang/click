# Unwritten storage read through an equal pointer is refused

The contract holds `p[0]` unwritten and says that `q` is `p`, so `q[0]` is the
same unwritten cell.

```c filename=read.c
int f(int *p, int *q) {
    return q[0];
}
```

```click
verifying "read.c";
int32 f(int32* p, int32* q) {
    requires q == p;
    owns uninitialized(p[0..1]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
