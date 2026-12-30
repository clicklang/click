# Two bytes stored through two parameters are read whole

`x` and `y` are the two bytes of `*p`, and the function writes both, so `p[0]`
reads written bytes. The byte stored at the start of `*p` is narrower than the
read, and gives it no value.

```c filename=t.c
int f(short *p, unsigned char *x, unsigned char *y)
{
	x[0] = 1;
	y[0] = 5;
	int r = p[0];
	return r;
}
```

```click
resource box(q: int16*) {
    owns uninitialized(q[0..1]);
}
verifying "t.c";
int32 f(int16* p, uint8* x, uint8* y) {
    consumes uninitialized(x[0..1]);
    consumes uninitialized(y[0..1]);
    requires x == (p as (uint8 *));
    requires y == (p as (uint8 *)) + 1;
    ensures result == result;
} by {
    fold(box(p));
    unfold(box(p));
    step_until(function.exit);
}
```

```expect
pass
```
