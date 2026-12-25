# Unfolding an array does not write bytes inside its first element

An equality puts the unwritten bytes at `z` in the second half of `p[0]`.

```c filename=t.c
int f(int *p, unsigned char *x, unsigned char *z) { return p[0]; }
```

```click
resource pair(q: int32*) { owns uninitialized(q[0..2]); }
verifying "t.c";
int32 f(int32* p, uint8* x, uint8* z) {
    consumes p[1..2];
    consumes x[0..2];
    consumes uninitialized(z[0..2]);
    requires x == (p as (uint8 *));
    requires z == (p as (uint8 *)) + 2;
    ensures result == result;
} by {
    fold(pair(p));
    unfold(pair(p));
}
```

```expect
fail: read of uninitialized storage
```
