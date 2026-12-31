# Every name of a freed hidden block is unusable

The resource gives its block two names through another pointer it hides. The
caller knew neither equality, and `y` is as unusable as `x`.

```c filename=t.c
void ec(int *x, int *y);
int f(int *x, int *y) {
    int c = 0;
    ec(x, y);
    c = y == 0;
    return c;
}
```

```click
verifying "t.c";

resource c(x: int32*, y: int32*) {
    let r: int32* where r == x;
    let q: int32* where q == r;
    fact r == y;
    owns allocation(q, 4);
    owns q[0..1];
}

extern void ec(int32* x, int32* y) { consumes c(x, y); }

int32 f(int32* x, int32* y) {
    consumes c(x, y);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
