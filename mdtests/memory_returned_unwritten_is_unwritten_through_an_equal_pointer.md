# Memory returned unwritten is unwritten through an equal pointer

No store is involved: `p` was written on entry, `g` returned it unwritten, and
`z` is the same pointer.

```c filename=t.c
void g(unsigned char *p);
int f(unsigned char *p, unsigned char *z)
{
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
