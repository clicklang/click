# Unfolding an array does not write an element an equality starts before

`z` starts inside `p[0]` and runs to the end of the array, so `p[2]` is
unwritten although no equality is about an address in it.

```c filename=t.c
int f(int *p, unsigned char *x, unsigned char *z) { return p[2]; }
```

```click
resource ints(q: int32*) { owns uninitialized(q[0..4]); }
verifying "t.c";
int32 f(int32* p, uint8* x, uint8* z) {
    consumes x[0..2];
    consumes uninitialized(z[0..14]);
    requires x == (p as (uint8 *));
    requires z == (p as (uint8 *)) + 2;
    ensures result == result;
} by {
    fold(ints(p));
    unfold(ints(p));
}
```

```expect
fail: read of uninitialized storage
```
