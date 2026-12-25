# A global a call took at a compared address is not read

The call takes `*p`, and the program's own comparison says that `p` is the address
of `s`.

```c filename=t.c
int s;
void mess(int *d);
void g(int *p) { mess(p); }
int top(int *p)
{
	if (p == &s) {
		g(p);
		return s;
	}
	return 0;
}
```

```click
verifying "t.c";
extern void mess(int32* d) {
    consumes *d;
    produces uninitialized(*d);
}
void g(int32* p) {
    consumes *p;
}
int32 top(int32* p) {
    consumes *p;
}
```

```expect
fail: missing resource fact
```
