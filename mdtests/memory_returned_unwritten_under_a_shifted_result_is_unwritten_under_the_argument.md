# Memory returned unwritten under a shifted result is unwritten under the argument

Only `g`'s own `ensures` relates the bytes returned unwritten to `p`, so the call
forgets what was written in the memory it consumed.

```c filename=t.c
unsigned char *g(unsigned char *p);
int f(unsigned char *p)
{
	unsigned char *q = g(p);
	return p[2];
}
```

```click
verifying "t.c";
extern uint8* g(uint8* p) {
    consumes p[0..4];
    produces uninitialized(result[0..4]);
    ensures result == p + 1;
}
int32 f(uint8* p) {
    consumes p[0..4];
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
