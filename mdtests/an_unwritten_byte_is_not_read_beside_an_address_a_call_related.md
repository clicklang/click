# An unwritten byte is not read beside an address a call related

`back` returns `a`, as `result + 2 == a + 2` says. Nobody wrote `a[3]`, so `q[3]`
is not read, although the fact names only its neighbour.

```c filename=t.c
unsigned char *back(unsigned char *u);
int f(void)
{
	unsigned char a[4];
	a[0] = 1;
	a[1] = 1;
	unsigned char *q = back(a + 2);
	return q[3];
}
```

```click
verifying "t.c";
extern uint8* back(uint8* u) {
    ensures result + 2 == u;
}
int32 f() {
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
