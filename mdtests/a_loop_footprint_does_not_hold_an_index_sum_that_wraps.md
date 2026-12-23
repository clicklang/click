# A loop footprint does not hold an index sum that wraps

`i` and `j` are both `INT_MIN`, so their sum is zero in a 32-bit word, but
`q` is `2^32` elements below `p`. The loop declares that it writes only `p[0]`,
so it may not write `q[0]`, and `q[0]` is not unchanged.

```c filename=t.c
int f(int *p, int *q, int i, int j) {
    int k = 0;
    while (k < 1) {
        *q = 5;
        k = k + 1;
    }
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32 *p, int32 *q, int32 i, int32 j) {
    owns p[0..1];
    owns q[0..1];
    requires i == -2147483648;
    requires j == -2147483648;
    requires q == (p + i) + j;
    ensures q[0] == old(q[0]);
} by {
    step();
    step();
    loop {
        decreases 1 - k;
        invariant k >= 0;
        invariant k <= 1;
        owns p[0..1];
    }
    step();
    close();
}
```

```expect
fail: missing resource fact `owns q[0]`
```
