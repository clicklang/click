# A pointer an equal tagged word carries is not used after a call

`w` carries the hidden pointer with its low bit set. The word that carries `x`
that way is `v`, and `w` is equal to it. So `x` is the block that the call
frees.

```c filename=word.c
void end(unsigned long w);
int f(int *x, unsigned long v, unsigned long w) {
    end(w);
    return x == 0;
}
```

```click
verifying "word.c";

resource held(w: uint64) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
    fact w == address(q) + 1u64;
}

extern void end(uint64 w) {
    consumes held(w);
}

int32 f(int32* x, uint64 v, uint64 w) {
    consumes held(w);
    requires v == address(x) + 1u64;
    requires w == v;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
