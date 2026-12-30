# a pointer into the block a tagged word carries is not used after a call

`w` is three past the hidden pointer and one past `x`, so `x` is two bytes into
the block that the call frees.

```c filename=word.c
void end(signed char *x, unsigned long w);
int f(signed char *x, unsigned long w) {
    end(x, w);
    return x == 0;
}
```

```click
verifying "word.c";

resource held(w: uint64) {
    let q: int8* where 0 == 0;
    owns allocation(q, 8);
    owns q[0..8];
    fact w == address(q) + 3u64;
}

extern void end(int8* x, uint64 w) {
    consumes held(w);
}

int32 f(int8* x, uint64 w) {
    consumes held(w);
    requires w == address(x) + 1u64;
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
