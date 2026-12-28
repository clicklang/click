# A pointer a bounded distance past a freed block is usable

The bounds of `n` keep `x`, in another block, at or past the end of the block at
`x - n`.

```c filename=t.c
void ec(int *x, int n);
int f(int *x, int n) {
    ec(x, n);
    return x == 0;
}
```

```click
verifying "t.c";

extern void ec(int32* x, int32 n) {
    requires 4 <= n and n <= 9;
    consumes allocation(x - n, 16);
    consumes (x - n)[0..4];
}

int32 f(int32* x, int32 n) {
    requires 4 <= n and n <= 9;
    consumes allocation(x - n, 16);
    consumes (x - n)[0..4];
    views x[0..1];
    ensures 0 == 0;
}
```

```expect
pass
```
