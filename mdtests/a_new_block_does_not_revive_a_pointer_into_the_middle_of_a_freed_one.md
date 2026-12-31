# A new block does not revive a pointer into the middle of a freed one

`gc` returns a block described by the same argument.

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
    let q: int32* where q + 1 == x;
    owns allocation(q, 8);
    owns q[0..2];
}

extern void ec(int32* x) { consumes c(x); }
extern void gc(int32* x) { produces c(x); }

int32 f(int32* x) {
    owns c(x);
    requires x != 0;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
