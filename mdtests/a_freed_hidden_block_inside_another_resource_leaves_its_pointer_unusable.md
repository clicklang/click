# A freed hidden block inside another resource leaves its pointer unusable

The block and what is known about its pointer are one resource further in.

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

resource o(x: int32*) {
    owns c(x);
}

extern void ec(int32* x) { consumes o(x); }
extern void gc(int32* x) { produces o(x); }

int32 f(int32* x) {
    requires x != 0;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
