# A call that places a local hands it back written

`get` returns written memory, and `same` says afterwards that it is `x`.
`same` owns the bytes, so it hands them back written under both names, and
`return x` is accepted.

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
	return x;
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
    owns a[0..1];
    ensures a == b;
}
int32 f() {
    ensures result == result;
}
```

```expect
pass
```
