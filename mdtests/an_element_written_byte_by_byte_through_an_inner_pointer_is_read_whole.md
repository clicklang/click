# An element written byte by byte through an inner pointer is read whole

The stores through `z` write the last two bytes of `*p`, one at a time.

```c filename=t.c
int f(int *p, unsigned char *x, unsigned char *z)
{
	z[0] = 1;
	z[1] = 2;
	return *p;
}
```

```click
resource box(q: int32*) { owns *q; }
verifying "t.c";
int32 f(int32* p, uint8* x, uint8* z) {
    consumes x[0..2];
    consumes uninitialized(z[0..2]);
    requires x == (p as (uint8 *));
    requires z == (p as (uint8 *)) + 2;
    ensures result == result;
} by {
    step();
    step();
    fold(box(p));
    unfold(box(p));
}
```

```expect
pass
```
