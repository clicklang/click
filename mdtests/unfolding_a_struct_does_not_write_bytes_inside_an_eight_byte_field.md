# Unfolding a struct does not write bytes inside an eight-byte field

An equality puts the unwritten bytes at `z` in the last two bytes of `p->b`.

```c filename=t.c
struct l { long a; long b; };
int f(struct l *p, unsigned char *x, unsigned char *z) { return p->b == 0; }
```

```click
resource whole(q: struct l*) { owns *q; }
verifying "t.c";
int32 f(struct l* p, uint8* x, uint8* z) {
    consumes p->a;
    consumes x[0..6];
    consumes uninitialized(z[0..2]);
    requires x == (p as (uint8 *)) + 8;
    requires z == (p as (uint8 *)) + 14;
    ensures result == result;
} by {
    fold(whole(p));
    unfold(whole(p));
}
```

```expect
fail: has not initialized every byte of it
```
