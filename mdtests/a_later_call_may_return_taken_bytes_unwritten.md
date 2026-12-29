# A later call may return taken bytes unwritten

`take` takes the written `x`. `back` is a different call, and only its `ensures`
says that the unwritten memory it returns is `x`.

```c filename=t.c
void take(int *d);
int *back(int *d);
int f(void)
{
	int x = 1;
	take(&x);
	back(&x);
	return x;
}
```

```click
verifying "t.c";
extern void take(int32* d) {
    consumes d[0..1];
}
extern int32* back(int32* d) {
    produces uninitialized(result[0..1]);
    ensures result == d;
}
int32 f() {
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
