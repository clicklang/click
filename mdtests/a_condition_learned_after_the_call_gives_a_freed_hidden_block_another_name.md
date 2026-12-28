# A condition learned after the call gives a freed hidden block another name

The caller knows the hidden block as `y`. It learns after the call that the
block is `x` too.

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
    fact q == y and (n == 1 implies q == x);
}
extern void ec(int32* x, int32* y, int32 n) { consumes c(x, y, n); }
int32 f(int32* x, int32* y, int32 n) {
    consumes c(x, y, n);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
