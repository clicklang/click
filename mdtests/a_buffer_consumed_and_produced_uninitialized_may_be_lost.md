# A buffer consumed and produced uninitialized may be lost

`owns uninitialized(q[0..4])` promises the caller that what it wrote survives,
so `reset`, which gives the bytes to `drop`, cannot be stated with it. The pair
says that the bytes may come back unwritten. `unwritten` lends memory nothing
wrote, and `refill` writes it again before reading.

```c filename=t.c
void drop(unsigned char *q);
void reset(unsigned char *q)
{
	drop(q);
}
int unwritten(void)
{
	unsigned char p[4];
	reset(p);
	p[1] = 6;
	return p[1];
}
int refill(unsigned char *p)
{
	p[1] = 5;
	reset(p);
	p[1] = 6;
	return p[1];
}
```

```click
verifying "t.c";
extern void drop(uint8* q) {
    consumes uninitialized(q[0..4]);
    produces uninitialized(q[0..4]);
}
void reset(uint8* q) {
    consumes uninitialized(q[0..4]);
    produces uninitialized(q[0..4]);
}
int32 unwritten() {
    ensures result == 6;
}
int32 refill(uint8* p) {
    consumes p[0..4];
    produces uninitialized(p[0..4]);
    ensures result == 6;
}
```

```expect
pass
```
