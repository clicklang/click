# A global a call took under an equal name is not read

The call takes `*p`, which the contract states to be `s`.

```c filename=t.c
int s;
void mess(int *d);
void g(int *p) { mess(p); }
int top(int *p)
{
	g(p);
	return s;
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
    requires p == &s;
    consumes *p;
}
```

```expect
fail: missing resource fact
```
