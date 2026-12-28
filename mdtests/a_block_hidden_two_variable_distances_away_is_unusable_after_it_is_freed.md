# A block hidden two variable distances away is unusable after it is freed

The body says `x` is `n + m` elements into the block it hides. The call frees
that block, so `x` is a pointer into it.

```c filename=t.c
void ec(int *x, int n, int m);
int f(int *x, int n, int m) {
    int c = 0;
    ec(x, n, m);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

resource c(x: int32*, n: int32, m: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 16);
    owns q[0..4];
    fact 0 <= n and n < 2;
    fact 0 <= m and m < 2;
    fact q + n + m == x;
}

extern void ec(int32* x, int32 n, int32 m) { consumes c(x, n, m); }

int32 f(int32* x, int32 n, int32 m) {
    consumes c(x, n, m);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
