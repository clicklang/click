# Written cells beside an unwritten range are read

The facts place `p[i]` before the unwritten cells, and a cell written through
one pointer may be read through an equal one.

```c filename=read.c
int before(int *p, int n, int m, int i) {
    return p[i];
}
int through_equal(int *p, int *q) {
    p[0] = 4;
    return q[0];
}
```

```click
verifying "read.c";
int32 before(int32* p, int32 n, int32 m, int32 i) {
    requires 0 <= i and i < n and n < m and m < 100;
    owns p[0..n];
    owns uninitialized(p[n..m]);
    ensures result == old(p[i]);
}
int32 through_equal(int32* p, int32* q) {
    requires q == p;
    consumes uninitialized(p[0..1]);
    produces p[0..1];
    ensures result == 4;
}
```

```expect
pass
```
