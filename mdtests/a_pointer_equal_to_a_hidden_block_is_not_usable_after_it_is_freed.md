# A pointer equal to a hidden block is not usable after it is freed

`c(x)` says that the block it hides is the one at `x`. `ec` frees it, and that
`gc` returns another `c(x)` does not make `x` usable again.

```c filename=t.c
void ec(int *x);
void gc(int *x);
int f(int *x) {
    int c = 0;
    ec(x);
    gc(x);
    c = x == 0;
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
extern void gc(int32* x) { produces c(x); }

int32 f(int32* x) {
    owns 1 of c(x);
    requires x != 0;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
