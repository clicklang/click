# A field past the unwritten bytes of an equal pointer is read

Only the first two bytes of `*p` are unwritten, and `b` is after them.

```c filename=t.c
struct s { int a; int b; };
int f(struct s *p, unsigned char *x, unsigned char *y) {
    long s = 0;
    s = p->b;
    return 0;
}
```

```click
resource box(q: struct s*) { owns uninitialized(q->a); owns q->b; }
verifying "t.c";
int32 f(struct s* p, uint8* x, uint8* y) {
    consumes y[0..2];
    consumes p->b;
    consumes uninitialized(x[0..2]);
    requires y == (p as (uint8 *)) + 2;
    requires (p as (uint8 *)) == x;
    ensures result == 0;
} by {
    step();
    fold(box(p));
    unfold(box(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
