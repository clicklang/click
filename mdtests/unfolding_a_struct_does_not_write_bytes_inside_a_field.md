# Unfolding a struct does not write bytes inside a field

An equality puts the unwritten bytes at `z` in the second half of `p->b`.

```c filename=t.c
struct s { int a; int b; };
int f(struct s *p, unsigned char *x, unsigned char *z) { return p->b; }
```

```click
resource whole(q: struct s*) { owns uninitialized(*q); }
verifying "t.c";
int32 f(struct s* p, uint8* x, uint8* z) {
    consumes p->a;
    consumes x[0..2];
    consumes uninitialized(z[0..2]);
    requires x == (p as (uint8 *)) + 4;
    requires z == (p as (uint8 *)) + 6;
    ensures result == result;
} by {
    fold(whole(p));
    unfold(whole(p));
}
```

```expect
fail: read of uninitialized storage
```
