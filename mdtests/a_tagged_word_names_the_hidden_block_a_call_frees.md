# A tagged word names the hidden block a call frees

The body says `w` is the hidden block's address plus one. The caller knows
`w` is `x`'s address plus one, so `x` is the block the call freed.

```c filename=t.c
void ec(int *x, unsigned long w);
int f(int *x, unsigned long w) {
    int c = 0;
    ec(x, w);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

resource c(x: int32*, w: uint64) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact w == address(q) + 1u64;
    fact aligned(q, 4);
}

extern void ec(int32* x, uint64 w) { consumes c(x, w); }

int32 f(int32* x, uint64 w) {
    consumes c(x, w);
    requires w == address(x) + 1u64;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
