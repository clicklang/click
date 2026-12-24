# A conversion to floating point is not ordered with a call that changes its operand

On the second pass `q` holds `&x`, so the call may change `x` before or after the
other operand reads it.

```c filename=order.c
static int zero(int *p) { *p = 0; return 2; }
int f(void) {
    int x = 7;
    int *q = 0;
    int r = 0;
    int i;
    for (i = 0; i < 2; i++) {
        if (i == 1) { r = (int)((double)x * 2.0) + zero(q); }
        q = &x;
    }
    return r;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 2; }
```

```expect
fail: the call leaves `x`, read in the other operand, unchanged
```
