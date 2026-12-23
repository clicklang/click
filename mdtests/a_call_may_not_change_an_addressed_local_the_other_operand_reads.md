# A call that writes an addressed local is not ordered with a read of it

gcc returns 6 and clang returns 2, both at -O0 and at -O2.

```c filename=order.c
static int bump(int *p) { *p = 5; return 1; }
int f(void) { int x = 1; return x + bump(&x); }
```

```click
verifying "order.c";
int32 f() { ensures result == 6; }
```

```expect
fail: the call leaves `x`, read in the other operand, unchanged
```
