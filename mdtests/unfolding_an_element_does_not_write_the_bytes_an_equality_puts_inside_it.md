# Unfolding an element does not write the bytes an equality puts inside it

No equality is about `p` and the unwritten bytes together: `z` starts at the
third byte of `*p`.

```c filename=t.c
int f(int *p, unsigned char *x, unsigned char *z) { return *p; }
```

```click
resource box(q: int32*) { owns uninitialized(*q); }
verifying "t.c";
int32 f(int32* p, uint8* x, uint8* z) {
    consumes x[0..2];
    consumes uninitialized(z[0..2]);
    requires x == (p as (uint8 *));
    requires z == (p as (uint8 *)) + 2;
    ensures result == result;
} by {
    fold(box(p));
    unfold(box(p));
}
```

```expect
fail: read of uninitialized storage
```
