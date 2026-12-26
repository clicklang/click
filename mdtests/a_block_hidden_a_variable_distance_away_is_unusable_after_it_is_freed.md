# A block hidden a variable distance away is unusable after it is freed

The body says only that `x` is `n` elements into the block it hides. The call
frees that block, so `x` is a pointer into it.

```c filename=t.c
void ec(int *x, int n);
int f(int *x, int n) {
    int c = 0;
    ec(x, n);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

resource c(x: int32*, n: int32) {
    let q: int32* where 0 == 0;
    fact 0 <= n and n < 4;
    owns allocation(q, 16);
    owns q[0..4];
    fact q + n == x;
}

extern void ec(int32* x, int32 n) { consumes c(x, n); }

int32 f(int32* x, int32 n) {
    consumes c(x, n);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
