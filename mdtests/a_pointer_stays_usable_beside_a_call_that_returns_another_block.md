# A pointer stays usable beside a call that returns another block

`renew` frees the block at `x`, but `q` points to a block the caller still holds,
and `n` is the block that came back. Both stay usable.

```c filename=t.c
int *renew(int *x);
int *f(int *p, int *q) {
    int *n = renew(p);
    if (q == 0)
        return n;
    *n = *q;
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
    ensures result != 0;
    ensures result != x;
}
int32* f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    owns q[0..1];
    owns allocation(q, 4);
    produces result[0..1];
    produces allocation(result, 4);
}
```
```expect
pass
```
