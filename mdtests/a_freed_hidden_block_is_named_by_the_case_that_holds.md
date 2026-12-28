# A freed hidden block is named by the case that holds

The body says `x` is the block it hides or `w` is zero. The caller knows `w`
is one, so `x` is the block the call freed.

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
    fact q == x or w == 0u64;
}

extern void ec(int32* x, uint64 w) { consumes c(x, w); }

int32 f(int32* x, uint64 w) {
    consumes c(x, w);
    requires w == 1u64;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
