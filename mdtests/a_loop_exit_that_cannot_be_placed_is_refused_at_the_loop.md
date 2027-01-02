# A loop exit it cannot place is refused at the loop

The loop leaves `vec(n, d)` open beside `q`, which it did not declare. Nothing
lets the exit place `*n` and the cells of `d` beside `q[0]`, so it is refused at
the loop, and the caller's `q` is not dropped.

```c filename=t.c
void clear(int *n, int *d, int *q) {
    int k = 0;
    while (k < 1) {
        *n = 0;
        k = k + 1;
    }
    q[0] = 1;
}
```

```click
verifying "t.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void clear(int32* n, int32* d, int32* q) { owns vec(n, d); owns q[0..1]; requires *n == 1; } by {
    step(); step();
    loop { owns vec(n, d); invariant 0 <= k; invariant k <= 1; decreases 1 - k; }
    step_until(function.exit);
    close();
}
```

```expect
fail: what the loop leaves cannot be returned to the resources held outside it
```
