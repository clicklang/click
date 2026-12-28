# A buffer consumed and produced uninitialized is not read afterwards

`reset` may return the bytes unwritten, so `top` cannot read what it wrote
before the call.

```c filename=t.c
void reset(unsigned char *q);
int top(void)
{
	unsigned char p[4];
	p[1] = 5;
	reset(p);
	return p[1];
}
```

```click
verifying "t.c";
extern void reset(uint8* q) {
    consumes uninitialized(q[0..4]);
    produces uninitialized(q[0..4]);
}
int32 top() {
    ensures 0 == 0;
}
```

```expect
fail: read of uninitialized storage
```
