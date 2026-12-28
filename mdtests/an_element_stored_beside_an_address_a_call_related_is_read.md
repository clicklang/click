# An element stored beside an address a call related is read

The call says `q + 2 == a + 2`. A store at `q[i]` or `a[i]` writes the byte that
`q[i]` reads, also after another store may have hit it.

```c filename=t.c
unsigned char *back(unsigned char *u);
int through_q(unsigned long i)
{
	unsigned char a[4];
	unsigned char *q = back(a + 2);
	q[i] = 1;
	q[i] += 2;
	return q[i];
}
int through_a(unsigned long i)
{
	unsigned char a[4];
	unsigned char *q = back(a + 2);
	a[i] = 1;
	q[0] = 2;
	return q[i];
}
```

```click
verifying "t.c";
extern uint8* back(uint8* u) {
    ensures result + 2 == u;
}
int32 through_q(uint64 i) {
    requires i < 4u64;
    ensures 0 == 0;
}
int32 through_a(uint64 i) {
    requires i < 4u64;
    ensures 0 == 0;
}
```

```expect
pass
```
