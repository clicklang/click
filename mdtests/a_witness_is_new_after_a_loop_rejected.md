# a loop iteration may close a resource with another witness

The body stores another cell and closes `h(n, w)` with it, so the witness after
the loop is not the one before it.

```c filename=witness_after_loop.c
int g(unsigned long *n, unsigned long w, int *q) {
    unsigned long a;
    unsigned long b;
    int i;
    a = n[1];
    i = 0;
    while (i < 1) {
        n[0] = 8;
        n[1] = (unsigned long)q;
        i = i + 1;
    }
    b = n[1];
    if (a == b) return 5;
    return 7;
}
```

```click
resource h(n: uint64*, w: uint64) {
    owns n[0..2];
    let cell: int32* where w == address(cell) + n[0] and n[1] == address(cell);
}

verifying "witness_after_loop.c";

int32 g(uint64* n, uint64 w, int32* q) {
    consumes h(n, w);
    requires w == address(q) + 8u64;
    produces n[0..2];
    ensures result == 5;
} by {
    step();
    step();
    step();
    unfold(h(n, w));
    step();
    step();
    fold(h(n, w));
    loop {
        decreases 1 - i;
        invariant 0 <= i;
        owns h(n, w);
        initialize by { close(); }
        maintain by {
            unfold(h(n, w));
            step();
            step();
            fold(h(n, w));
            step();
            close();
        }
    }
    unfold(h(n, w));
    step();
    have a == b by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `a == b`
```
