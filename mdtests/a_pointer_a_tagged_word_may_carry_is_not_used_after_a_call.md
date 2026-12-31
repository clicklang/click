# a pointer a tagged word may carry is not used after a call

`w` carries the hidden pointer with one low bit of `w` and `x` with another.
When both bits are zero, `x` is the block that the call frees.

```c filename=word.c
void end(int *x, unsigned long w);
int f(int *x, unsigned long w) {
    end(x, w);
    return x == 0;
}
```

```click
verifying "word.c";

resource held(w: uint64) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact w == address(q) + (w & 1u64);
    fact aligned(q, 4);
}

extern void end(int32* x, uint64 w) {
    consumes held(w);
}

int32 f(int32* x, uint64 w) {
    consumes held(w);
    requires w == address(x) + (w & 2u64);
    requires aligned(x, 4);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
