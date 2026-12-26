# An integer equal to a freed hidden block names it

The body ties the block it hides to an integer. The caller knows that `x` has
that address, so `x` is a pointer into the freed block.

```c filename=t.c
void ec(unsigned long w);
int f(int *x, unsigned long w) {
    int c = 0;
    ec(w);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

resource c(w: uint64) {
    let q: int32* where w == address(q);
    owns allocation(q, 4);
    owns q[0..1];
}

extern void ec(uint64 w) { consumes c(w); }

int32 f(int32* x, uint64 w) {
    consumes c(w);
    requires w == address(x);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
