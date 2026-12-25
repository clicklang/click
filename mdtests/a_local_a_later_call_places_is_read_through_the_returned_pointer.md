# A local a later call places is read through the returned pointer

`get` returns written memory, and `same` says afterwards that it is `x`. The
write is known at `q`, so the program reads `*q`; `return x` is refused.

```c filename=t.c
void take(int *d);
int *get(void);
void same(int *a, int *b);
int f(void)
{
	int x = 1;
	take(&x);
	int *q = get();
	same(q, &x);
	return *q;
}
```

```click
verifying "t.c";
extern void take(int32* d) {
    consumes d[0..1];
}
extern int32* get() {
    produces result[0..1];
}
extern void same(int32* a, int32* b) {
    ensures a == b;
}
int32 f() {
    ensures result == result;
}
```

```expect
pass
```
