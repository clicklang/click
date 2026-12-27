# Memory returned unwritten under the result is unwritten under the argument

`g` returns its argument, with the bytes unwritten under the result's name.
Deciding the read once recursed without end.

```c filename=t.c
unsigned char *g(unsigned char *p);
int f(unsigned char *p)
{
	unsigned char *q = g(p);
	return p[1];
}
```

```click
verifying "t.c";
extern uint8* g(uint8* p) {
    consumes p[0..4];
    produces uninitialized(result[0..4]);
    ensures result == p;
}
int32 f(uint8* p) {
    consumes p[0..4];
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
