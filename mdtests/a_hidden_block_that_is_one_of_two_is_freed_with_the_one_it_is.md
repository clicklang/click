# A hidden block that is one of two is freed with the one it is

Where the opened body showed the block at `x`, the call may free it, and `x` may
not be used after it.

```c filename=t.c
void ec(int *x, int *y, int n);
int f(int *x, int *y, int n) {
    int c = 0;
    ec(x, y, n);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";
resource c(x: int32*, y: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact q == x or q == y;
}
extern void ec(int32* x, int32* y, int32 n) { consumes c(x, y, n); }
int32 f(int32* x, int32* y, int32 n) {
    consumes c(x, y, n);
    ensures 0 == 0;
} by {
    let { q: r } = unfold(c(x, y, n));
    if r == x {
        fold(c(x, y, n));
        step_until(function.exit);
        close();
    } else {
        fold(c(x, y, n));
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
