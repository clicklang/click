# An argument may update a name the other operand does not read

The global is read again around the call, and the argument assigns `i`, which
the other operand does not mention.

```c filename=order.c
int gx;
static int id(int a) { return a; }
int f(void) { int x = 1; int i = 3; return (gx + x) + id(i++); }
```

```click
verifying "order.c";
int32 f() { owns gx; requires gx == 1; ensures result == 5; }
```

```expect
pass
```
