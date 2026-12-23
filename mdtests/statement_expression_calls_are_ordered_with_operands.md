# A call inside a statement expression can change what the other operand reads

The local is read before or after the call, and its address has escaped.

```c filename=order.c
static int set(int *p) { *p = 5; return 1; }
int f(void) { int x = 1; int *p = &x; return x + ({ set(p); 1; }); }
```

```click
verifying "order.c";
int32 f() { ensures result == 6; }
```

```expect
fail: an expression call and a potentially aliased operand read are not supported
```
