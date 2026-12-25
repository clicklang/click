# Memory a later call returned written may be unwritten again

`get` returns written memory, and `lose` hands it back unwritten. Only `same`
says that it is `x`, whose own write was before `take`.

```c filename=t.c
void take(int *d);
int *get(void);
void lose(int *d);
void same(int *a, int *b);
int f(void)
{
	int x = 1;
	take(&x);
	int *q = get();
	lose(q);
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
extern void lose(int32* d) {
    consumes uninitialized(d[0..1]);
    produces uninitialized((d + 0)[0..1]);
}
extern void same(int32* a, int32* b) {
    ensures a == b;
}
int32 f() {
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
