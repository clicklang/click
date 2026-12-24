# Two updates of one object in an array initializer list

C11 6.7.9p23 leaves the elements indeterminately sequenced, so `a` is `{0, 1}`
or `{1, 0}`.

```c filename=order.c
int f(void) { int i = 0; int a[2] = { i++, i++ }; return a[0]; }
```

```click
verifying "order.c";
int32 f() { ensures result == 0; }
```

```expect
fail: a side effect and a value it may change in one initializer list are not supported
```
