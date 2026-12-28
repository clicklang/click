# Struct array initializers have no order

C11 6.7.9p23 leaves the elements of one list indeterminately sequenced.

```c filename=order.c
int gx;
struct s { int a; int b; };
static int bump(void) { gx = 7; return 0; }
int f(void) { struct s v[1] = { { bump(), gx } }; return v[0].b; }
```

```click
verifying "order.c";
int32 f() { owns gx; requires gx == 0; ensures result == 7; }
```

```expect
fail: a side effect and a value it may change in one initializer list are not supported
```
