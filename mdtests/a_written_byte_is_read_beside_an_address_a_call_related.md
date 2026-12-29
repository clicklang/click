# A written byte is read beside an address a call related

`back` returns `a`, as `result + 2 == a + 2` says. `a[1]` was written before the
call and `a[3]` after it, so both are read through `q`.

```c filename=t.c
unsigned char *back(unsigned char *u);
int f(void)
{
	unsigned char a[4];
	a[1] = 1;
	unsigned char *q = back(a + 2);
	a[3] = 1;
	int r = q[1];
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
pass
```
