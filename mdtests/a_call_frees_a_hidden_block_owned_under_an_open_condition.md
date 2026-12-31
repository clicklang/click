# A hidden block owned under an open condition may hold a view

`c(x, n)` owns the bytes of the block it hides only when `n` is one. When it
is not, `x` may be in that block, and `end` frees it.

```c filename=t.c
void end(int *x, int n);

int keep(int *x, int n) {
    end(x, n);
    return x[0];
}
```

```click
verifying "t.c";

resource k(p: int32*, n: int32) {
    if n == 1 { owns p[0..1]; }
}

resource c(x: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns k(q, n);
}

extern void end(int32* x, int32 n) {
    consumes c(x, n);
}

int32 keep(int32* x, int32 n) {
    views x[0..1];
    consumes c(x, n);
    ensures 0 == 0;
}
```

```expect
fail: verified call allocation retirement separation
```
