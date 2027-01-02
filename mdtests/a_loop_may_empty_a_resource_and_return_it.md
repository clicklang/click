# A loop may empty a resource and return it

The loop leaves `vec(n, d)` open, as `*n` and the cells it held. They were held
side by side, so only the memory outside the loop has to be apart from them.

```c filename=t.c
void clear(int *n, int *d) {
    int k = 0;
    while (k < 1) {
        *n = 0;
        k = k + 1;
    }
    k = 5;
}
```

```click
verifying "t.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void clear(int32* n, int32* d) { owns vec(n, d); requires *n == 1; } by {
    step(); step();
    loop { owns vec(n, d); invariant 0 <= k; invariant k <= 1; decreases 1 - k; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
