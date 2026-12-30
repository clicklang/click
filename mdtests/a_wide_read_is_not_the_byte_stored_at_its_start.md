# A wide read is not the byte stored at its start

`p[0]` takes the byte stored through `y` too, so it is not the 1 stored through
`x`.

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
    ensures result == 1;
} by {
    fold(box(p));
    unfold(box(p));
    step_until(function.exit);
}
```

```expect
fail: result == 1
```
