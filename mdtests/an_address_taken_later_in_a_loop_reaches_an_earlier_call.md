# A call may write a local whose address an earlier pass took

On the second pass `q` holds `&x`, so `x + bump(q)` is 2 or 6 by evaluation
order.

```c filename=order.c
static int bump(int *p) { *p = 5; return 1; }
int f(void) {
    int x = 1;
    int *q = 0;
    int r = 0;
    int i;
    for (i = 0; i < 2; i++) {
        if (i == 1) { r = x + bump(q); }
        q = &x;
    }
    return r;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 6; }
```

```expect
fail: the call leaves `x`, read in the other operand, unchanged
```
