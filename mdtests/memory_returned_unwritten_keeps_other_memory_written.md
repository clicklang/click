# Memory returned unwritten keeps other memory written

`g` returns `p[0..4]` unwritten. The bytes of `z` are separate and stay written,
and a store after the call makes `p[2]` readable.

```c filename=t.c
void g(unsigned char *p);
int f(unsigned char *p, unsigned char *z)
{
	z[1] = 5;
	g(p);
	p[2] = 6;
	return z[1] + p[2];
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
    owns z[0..4];
    ensures result == result;
}
```

```expect
pass
```
