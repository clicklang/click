# An assignment and an update of its own target are unsequenced

C11 6.5p2 makes `x = x++` undefined.

```c filename=order.c
int f(void) { int x = 1; x = x++; return x; }
```

```click
verifying "order.c";
int32 f() { ensures result == 1; }
```

```expect
fail: `x` is assigned and updated in one expression without a sequence point between them
```
