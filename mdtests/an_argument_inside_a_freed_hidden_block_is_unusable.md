# An argument inside a freed hidden block is unusable

The hidden block starts one element before `x` itself.

```c filename=t.c
void ec(int *x);
int f(int *x) {
    int c = 0;
    ec(x);
    c = x == 0;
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

int32 f(int32* x) {
    consumes c(x);
    requires x != 0;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
