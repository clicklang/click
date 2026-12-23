# an equal tagged address does not pick a witness

One past the end of `x` can have the address of `y`. The word names an address,
so it does not say which of the two pointers the resource was closed with.
A tag on the word changes nothing.

```c filename=witness_one_past.c
int own(int *y, unsigned long w) { return 0; }
int two(int *x, int *y, unsigned long w) { return 0; }

int run(void) {
    int x[1];
    int y[1];
    unsigned long w;
    x[0] = 3;
    y[0] = 4;
    w = (unsigned long)(x + 1) + 8;
    if (w == (unsigned long)y + 8) {
        own(y, w);
        two(x, y, w);
        return 7;
    }
    return 5;
}
```

```click
resource h(w: uint64, p: int32*) {
    let c: int32* where w == address(c) + 8u64 and c == p;
    owns c[0..1];
}

verifying "witness_one_past.c";

int32 own(int32* y, uint64 w) {
    requires w == address(y) + 8u64;
    consumes y[0..1];
    produces h(w, y);
} by {
    fold(h(w, y));
    step_until(function.exit);
    close();
}

int32 two(int32* x, int32* y, uint64 w) {
    requires w == address(x + 1) + 8u64;
    consumes h(w, y);
    produces y[0..1];
    ensures x + 1 == y;
} by {
    unfold(h(w, y));
    step_until(function.exit);
    close();
}

int32 run() {
    ensures result == 5;
}
```

```expect
fail: missing resource fact `owns y[0]`
```
