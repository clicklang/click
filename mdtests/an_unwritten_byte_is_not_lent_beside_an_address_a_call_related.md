# An unwritten byte is not lent beside an address a call related

The call says `q + 2 == a + 2`, so `q + 3` is `a + 3`, which nothing wrote. `rd`
reads the byte it is lent.

```c filename=t.c
unsigned char *back(unsigned char *u);
int rd(const unsigned char *a);
int f(void)
{
	unsigned char a[4];
	a[0] = 1;
	unsigned char *q = back(a + 2);
	return rd(q + 3);
}
```

```click
verifying "t.c";
extern uint8* back(uint8* u) {
    ensures result + 2 == u;
}
extern int32 rd(const uint8* a) {
    views a[0..1];
}
int32 f() {
    ensures 0 == 0;
}
```

```expect
fail: has not initialized every byte
```
