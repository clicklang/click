# Unfolding through a shifted equal pointer does not write its byte

`one(z)` owns the single byte `z[1]`, which the equality `p == z + 1` places at
the unwritten `p[0]`.

```c filename=t.c
int f(unsigned char *p, unsigned char *z) { return z[1]; }
```

```click
resource one(q: uint8*) { owns uninitialized(q[1..2]); }
verifying "t.c";
int32 f(uint8* p, uint8* z) {
    owns uninitialized(p[0..1]);
    requires p == z + 1;
    ensures result == result;
} by {
    fold(one(z));
    unfold(one(z));
}
```

```expect
fail: read of uninitialized storage
```
