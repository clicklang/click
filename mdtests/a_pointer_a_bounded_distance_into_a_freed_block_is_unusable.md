# A pointer a bounded distance into a freed block is unusable

The bounds of `n` put `x` inside the block at `x - n`, whichever value `n` has.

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
    requires 0 <= n and n <= 3;
    consumes allocation(x - n, 16);
    consumes (x - n)[0..4];
}

int32 f(int32* x, int32 n) {
    requires 0 <= n and n <= 3;
    consumes allocation(x - n, 16);
    consumes (x - n)[0..4];
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
