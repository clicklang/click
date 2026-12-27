# Array initializers have no order

C11 6.7.9p23 leaves the elements of one list indeterminately sequenced, so `gx` is read before or after the call.

```c filename=order.c
int gx;
static int bump(void) { gx = 7; return 0; }
int f(void) { int a[2] = { gx, bump() }; return a[0]; }
```

```click
verifying "order.c";
int32 f() { owns gx; requires gx == 0; ensures result == 0; }
```

```expect
fail: a side effect and a value it may change in one initializer list are not supported
```
