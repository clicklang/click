# A hidden block received from one call and freed by another leaves its pointer unusable

The caller never held `c(x)` at entry, so only the resource it received says that
the freed block is the one at `x`.

```c filename=t.c
void ec(int *x);
void gc(int *x);
int f(int *x) {
    int c = 0;
    gc(x);
    ec(x);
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
    requires x != 0;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
