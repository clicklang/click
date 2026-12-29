# A call may not free a hidden block named only under a condition

The body says `x` is the block it hides when `n` is one. After the call nothing
could name the freed block, so what the body says would be lost, and `x` with it
when `n` turns out to be one. The caller has to decide `n == 1` before the call.

```c filename=t.c
void ec(int *x, int *y, int n);
int f(int *x, int *y, int n) {
    int c = 0;
    ec(x, y, n);
    if (n == 1) { c = x == 0; }
    return c;
}
```

```click
verifying "t.c";
resource c(x: int32*, y: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact n == 1 implies q == x;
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
