# Another pointer is usable after a hidden block is freed

Nothing says that `y` points into the block that `ec` frees.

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
    let q: int32* where q == x;
    owns allocation(q, 4);
    owns q[0..1];
}

extern void ec(int32* x) { consumes c(x); }

int32 f(int32* x, int32* y) {
    consumes c(x);
    requires y != 0;
    ensures result == 0;
}
```

```expect
pass
```
