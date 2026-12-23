# An address formed later in a loop reaches the next iteration

The second iteration calls `bump` with the address of `x`, so `x + bump(p)` may read 1 or 7. clang returns 1 and gcc returns 7.

```c filename=order.c
static int bump(int *p) { if (p) { *p = 7; } return 0; }
int f(void) {
    int x = 1;
    int *p = 0;
    int r = 0;
    int i = 0;
    while (i < 2) {
        { r = x + bump(p); }
        p = &x;
        i++;
    }
    return r;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 7; }
```

```expect
fail: taking the address of `x` after an unsequenced use of it in the same loop is not supported
```
