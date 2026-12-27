# Memory returned unwritten forgets an earlier store

`g` may free or reuse the bytes it consumes: what it returns is unwritten, so the
store before the call says nothing about the read after it.

```c filename=t.c
void g(unsigned char *p);
int f(unsigned char *p, unsigned char *z)
{
	p[1] = 5;
	g(p);
	return p[1];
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
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
