# An argument may not update a local the other operand reads

The global `gx` is read again around the call. That says nothing about the local
`x`, which the argument assigns. gcc and clang both return 6.

```c filename=order.c
int gx;
static int id(int a) { return a; }
int f(void) { int x = 1; return (gx + x) + id(x = 5); }
```

```click
verifying "order.c";
int32 f() { owns gx; requires gx == 0; ensures result == 10; }
```

```expect
fail: an expression call and a potentially aliased operand read are not supported
```
