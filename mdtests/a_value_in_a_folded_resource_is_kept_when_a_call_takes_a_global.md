# A value in a folded resource is kept when a call takes a global

`take` takes the global `t`. The folded `vec` stays with `f`, so `*n` still has
the value it had before the call.

```c filename=t.c
int t;
void take(int *d);
int f(int *n, int *d)
{
	take(&t);
	return *n;
}
```

```click
verifying "t.c";
resource vec(n: int32*, d: int32*) {
    owns n[0..1];
    owns d[0..n[0]];
}
extern void take(int32* d) {
    consumes *d;
}
int32 f(int32* n, int32* d) {
    owns vec(n, d);
    consumes t;
    requires *n == 1;
    ensures result == 1;
}
```

```expect
pass
```
