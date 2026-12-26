# A parameter taken and returned unwritten by a later call is not read

`same` states that the unwritten memory `get` returned is `p` only after both
calls, so the write to `*p` counted for `*q`.

```c filename=t.c
void take(int *d);
int *get(void);
void same(int *a, int *b);
int f(int *p)
{
	*p = 1;
	take(p);
	int *q = get();
	same(q, p);
	return *p;
}
```

```click
verifying "t.c";
extern void take(int32* d) {
    consumes d[0..1];
}
extern int32* get() {
    produces uninitialized(result[0..1]);
}
extern void same(int32* a, int32* b) {
    ensures a == b;
}
int32 f(int32* p) {
    consumes p[0..1];
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
