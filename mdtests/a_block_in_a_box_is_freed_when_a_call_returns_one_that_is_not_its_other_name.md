# A block in a box is freed when a call returns one that is not its other name

`renew` takes `box(p, k)`, which may own the block at `p`, and says that the block
it returns is not `x`. Since `p == x`, the block at `p` may have been freed, and
`x` pointed to it.

```c filename=t.c
int *renew(int *p, int *x, int k);
void release(int *x);
int f(int *p, int *x, int k) {
    int *n = renew(p, x, k);
    int null = x == 0;
    release(n);
    return null;
}
```
```click
verifying "t.c";
resource box(x: int32*, k: int32) {
    if k != 0 {
        owns x[0..1];
        owns allocation(x, 4);
    }
}
extern int32* renew(int32* p, int32* x, int32 k) {
    requires p == x;
    consumes box(p, k);
    produces result[0..1];
    produces allocation(result, 4);
    ensures result != x;
}
extern void release(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
}
int32 f(int32* p, int32* x, int32 k) {
    requires p == x;
    consumes box(p, k);
    ensures 0 == 0;
}
```
```expect
fail: use of a pointer into a freed allocation
```
