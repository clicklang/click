# A pointer into the middle of a freed hidden block is unusable

The hidden block starts one element before `x`, and `y` equals `x`.

```c filename=t.c
void ec(int *x);
int f(int *x, int *y) {
    int c = 0;
    ec(x);
    c = y == 0;
    return c;
}
```

```click
verifying "t.c";

resource c(x: int32*) {
    let q: int32* where q + 1 == x;
    owns allocation(q, 8);
    owns q[0..2];
}

extern void ec(int32* x) { consumes c(x); }

int32 f(int32* x, int32* y) {
    consumes c(x);
    requires x == y;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
