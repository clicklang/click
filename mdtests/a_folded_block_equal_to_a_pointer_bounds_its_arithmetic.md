# A folded block equal to a pointer bounds its arithmetic

The folded resource owns the block at `r`, so `r + 1` is in bounds.

```c filename=t.c
int *next(int *r) {
    int *s = r + 1;
    return s;
}
```

```click
verifying "t.c";

resource c(x: int32*) {
    let q: int32* where q == x;
    owns allocation(q, 4);
    owns q[0..1];
}

int32* next(int32* r) {
    owns c(r);
    ensures result == r + 1;
}
```

```expect
pass
```
