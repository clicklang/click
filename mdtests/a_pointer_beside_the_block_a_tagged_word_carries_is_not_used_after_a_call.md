# A pointer beside the block a tagged word carries is not used after a call

The hidden block starts at `w - 1` and `x` is `w - 4`, so `x` is not in it. The
program is correct, and refused: a pointer that a word ties to the hidden one with
another tag may be in the block, and the tags are not compared.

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
}

extern void ec(int32* x, uint64 w) { consumes c(x, w); }

int32 f(int32* x, uint64 w) {
    consumes c(x, w);
    requires w == address(x) + 4u64;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
