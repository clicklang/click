# A wide read of bytes written through two parameters

`x` and `y` are the two bytes of `*p`. The caller wrote `*x`, and the function
writes `*y`, so `p[0]` reads written bytes only.
`through_a_result` reads them through a pointer that a call returned.

```c filename=t.c
int f(short *p, unsigned char *x, unsigned char *y)
{
	y[0] = 5;
	int r = p[0];
	return r;
}
short *same(unsigned char *u);
int through_a_result(unsigned char *x, unsigned char *y)
{
	short *q = same(x);
	y[0] = 5;
	return *q;
}
```

```click
resource box(q: int16*) {
    owns uninitialized(q[0..1]);
}
verifying "t.c";
int32 f(int16* p, uint8* x, uint8* y) {
    consumes x[0..1];
    consumes uninitialized(y[0..1]);
    requires x == (p as (uint8 *));
    requires y == (p as (uint8 *)) + 1;
    ensures result == result;
} by {
    fold(box(p));
    unfold(box(p));
    step_until(function.exit);
}
extern int16* same(uint8* u) {
    ensures (result as (uint8 *)) == u;
}
int32 through_a_result(uint8* x, uint8* y) {
    consumes x[0..1];
    consumes uninitialized(y[0..1]);
    requires y == x + 1;
    ensures result == result;
} by {
    step();
    step();
    step();
    fold(box(q));
    unfold(box(q));
    step_until(function.exit);
}
```

```expect
pass
```
