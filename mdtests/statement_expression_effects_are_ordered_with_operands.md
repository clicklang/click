# A statement expression can change what the other operand reads

C leaves the operands of `+` unsequenced: clang returns 1 here and gcc returns 6.

```c filename=order.c
int f(void) { int x = 1; return x + ({ x = 5; 1; }); }
```

```click
verifying "order.c";
int32 f() { ensures result == 6; }
```

```expect
fail: an assignment expression and an unsequenced operand read are not supported
```
