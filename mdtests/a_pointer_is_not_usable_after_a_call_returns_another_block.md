# A pointer is not usable after a call returns another block

`renew` takes the block at `x` and returns one that it says is not `x`. The block
at `x` was not given back, so it is freed, and `q` pointed into it.

```c filename=t.c
int *renew(int *x);
int *f(int *p, int *q, int *other) {
    int *n = renew(p);
    if (q == other)
        return n;
    return n;
}
```
```click
verifying "t.c";
extern int32* renew(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
    produces result[0..1];
    produces allocation(result, 4);
    ensures result != x;
}
int32* f(int32* p, int32* q, int32* other) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires q == p;
    produces result[0..1];
    produces allocation(result, 4);
}
```
```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
