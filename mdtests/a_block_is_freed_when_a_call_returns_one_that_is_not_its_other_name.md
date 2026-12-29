# A block is freed when a call returns one that is not its other name

`renew` takes the block at `p`, and says that the one it returns is not `x`. Since
`p == x`, the block at `p` did not come back, and `x` pointed to it.

```c filename=t.c
int *renew(int *p, int *x);
void release(int *x);
int f(int *p, int *x) {
    int *n = renew(p, x);
    int null = x == 0;
    release(n);
    return null;
}
```
```click
verifying "t.c";
extern int32* renew(int32* p, int32* x) {
    requires p == x;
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
    requires p == x;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 == 0;
}
```
```expect
fail: use of a pointer into a freed allocation
```
