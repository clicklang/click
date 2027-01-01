# A block is freed when a branch finds it at the address a call does not return

`renew` says that the block it returns is not `x`. The branch shows that `x` and
`p` have one address, so the block at `p` did not come back.

```c filename=t.c
int *renew(int *p, int *x);
void release(int *x);
int f(int *p, int *x) {
    int *n;
    int null;
    if (p != x) {
        release(p);
        return 0;
    }
    n = renew(p, x);
    null = p == 0;
    release(n);
    return null;
}
```
```click
verifying "t.c";
extern int32* renew(int32* p, int32* x) {
    consumes p[0..1];
    consumes allocation(p, 4);
    produces result[0..1];
    produces allocation(result, 4);
    ensures result != x;
}
extern void release(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
}
int32 f(int32* p, int32* x) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 == 0;
}
```
```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
