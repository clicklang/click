# Memory returned unwritten forgets a store through an equal pointer

The store went through `z`, which equals the `p` that `g` returned unwritten.
Deciding the read once recursed without end.

```c filename=t.c
void g(unsigned char *p);
int f(unsigned char *p, unsigned char *z)
{
	z[1] = 5;
	g(p);
	return z[1];
}
```

```click
verifying "t.c";
extern void g(uint8* p) {
    consumes p[0..4];
    produces uninitialized(p[0..4]);
}
int32 f(uint8* p, uint8* z) {
    consumes p[0..4];
    requires z == p;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
