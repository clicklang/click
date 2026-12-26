# A pointer into the middle of a freed hidden block may not be passed

The use after the free is the argument of the next call.

```c filename=t.c
void ec(int *x);
void gc(int *x);
int f(int *x) {
    ec(x);
    gc(x);
    return 0;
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
extern void gc(int32* x) { produces c(x); }

int32 f(int32* x) {
    owns c(x);
    ensures result == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
