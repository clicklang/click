# A pointer equal to one a call may have freed is not used

`z` is `x`, and the call may have freed the block at `x`.

```c filename=t.c
void ec(int *x, int *y, int n);
int f(int *x, int *y, int *z, int n) {
    ec(x, y, n);
    return z == 0;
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
int32 f(int32* x, int32* y, int32* z, int32 n) {
    consumes c(x, y, n);
    requires z == x;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
