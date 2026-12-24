# A call may not change the sign of a zero the other operand reads

On the second pass `q` holds `&x`. The two zeros are equal under C's `==`, but
`1.0f / x` tells them apart, so the check compares representations.

```c filename=order.c
static int flip(float *p) { *p = -0.0f; return 1; }
int f(void) {
    float x = 0.0f;
    float *q = 0;
    int r = 0;
    int i;
    for (i = 0; i < 2; i++) {
        if (i == 1) { r = (1.0f / x > 0.0f) + flip(q); }
        q = &x;
    }
    return r;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 1; }
```

```expect
fail: the call leaves `x`, read in the other operand, unchanged
```
