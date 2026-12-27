# A global a call took is not read without an owner

`f` takes `s` and leaves it unwritten. `top` holds nothing of `s` afterwards, so it
may not read it.

```c filename=t.c
int s;
void mess(int *d);
void f(void) { mess(&s); }
int top(void)
{
	f();
	return s;
}
```

```click
verifying "t.c";
extern void mess(int32* d) {
    consumes *d;
    produces uninitialized(*d);
}
void f() {
    consumes s;
}
int32 top() {
    consumes s;
}
```

```expect
fail: missing resource fact
```
