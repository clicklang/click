# A handed-back range that moves over its own pointer keeps no earlier value

`give` hands back `*a->q` and `*a->r`, and may change `a->q` and `a->r`
first. Here `a->q` comes back as `a`, so the first range covers both
pointers, and `a->r` comes back as `y`. The places the two pointers named
before the call say nothing about that.

```c filename=run.c
struct s { struct s *q; int *r; };
void hide(struct s *a, int *y);
void give(struct s *a, int *y);
int f(void) {
    int x = 1, y = 2;
    struct s o, a;
    a.q = &o; a.r = &x;
    hide(&a, &y);
    give(&a, &y);
    return y;
}
```

```click
verifying "run.c";
abstract resource hidden();
extern void hide(struct s* a, int32* y) {
    consumes a[0..1];
    consumes *y;
    produces hidden();
    ensures a->q == old(a->q);
    ensures a->r == old(a->r);
    ensures *y == old(*y);
}
extern void give(struct s* a, int32* y) {
    consumes hidden();
    produces a->q[0..1];
    produces a->r[0..1];
    ensures a->q == a;
    ensures a->r == y;
    ensures *y == 9;
}
int32 f() { ensures result == 2; }
```

```expect
fail: `ensures result == 2` failed
```
