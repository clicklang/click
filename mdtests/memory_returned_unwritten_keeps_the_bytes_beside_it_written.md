# Memory returned unwritten keeps the bytes beside it written

`g` returns `p[0..2]` unwritten; `p[3]` was never handed over.

```c filename=t.c
void g(unsigned char *p);
int f(unsigned char *p)
{
	p[3] = 5;
	g(p);
	return p[3];
}
```

```click
verifying "t.c";
extern void g(uint8* p) {
    consumes p[0..2];
    produces uninitialized(p[0..2]);
}
int32 f(uint8* p) {
    consumes p[0..4];
    ensures result == result;
}
```

```expect
pass
```
