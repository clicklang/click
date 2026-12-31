# A block with a claimed position has every smaller one

`defined(p + n)` through a byte view says the block of `y` contains both `p`
and `p + n`, so it contains `p + i` for each `i` between, counted in the
elements the claim uses.

```c filename=smaller_positions.c
int bytes(int *y, int n, int i) { return 0; }
int words(int *y, long n, long i) { return 0; }
int size(int *y, unsigned long n, unsigned long i) { return 0; }
```

```click
verifying "smaller_positions.c";

int32 bytes(int32* y, int32 n, int32 i) {
    requires defined((y as (uint8*)) + n);
    requires 0 <= i and i <= n;
    ensures defined((y as (uint8*)) + i);
}

int32 words(int32* y, int64 n, int64 i) {
    requires defined(((y as (uint8*)) as (int32*)) + n);
    requires n <= 1000 and 0 <= i and i <= n;
    ensures defined(((y as (uint8*)) as (int32*)) + i);
}

int32 size(int32* y, uint64 n, uint64 i) {
    requires defined((y as (uint8*)) + n);
    requires n <= 1000 and i <= n;
    ensures defined((y as (uint8*)) + i);
}
```

```expect
pass
```
