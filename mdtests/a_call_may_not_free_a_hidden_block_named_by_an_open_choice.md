# A call may not free a hidden block named by an open choice

Whether the body hides the block at `x` or the one at `y` depends on `n`. After
the call nothing could name the freed block, so the caller has to decide
`n == 1` first.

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
    fact q == (if n == 1 { x } else { y });
}
extern void ec(int32* x, int32* y, int32 n) { consumes c(x, y, n); }
int32 f(int32* x, int32* y, int32 n) {
    consumes c(x, y, n);
    ensures 0 == 0;
}
```

```expect
fail: decide it before the call
```
