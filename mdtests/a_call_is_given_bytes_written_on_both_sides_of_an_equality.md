# A call is given bytes written on both sides of an equality

One byte came in written under `y`; the other is unwritten until `x[0]` is stored,
and the box is folded after that store.

```c filename=t.c
void g(short *q);
int f(short *p, unsigned char *x, unsigned char *y) {
    x[0] = 5;
    g(p);
    return 0;
}
```

```click
resource box(q: int16*) {
    owns q[0..1];
}
verifying "t.c";
extern void g(int16* q) {
    views q[0..1];
}
int32 f(int16* p, uint8* x, uint8* y) {
    consumes uninitialized(x[0..1]);
    consumes y[0..1];
    requires x == (p as (uint8 *));
    requires y == (p as (uint8 *)) + 1;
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
