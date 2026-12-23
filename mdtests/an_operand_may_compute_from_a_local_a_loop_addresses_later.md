# An operand may compute anything from a local a loop addresses later

The call leaves `x`, `y` and the NaN `z` unchanged, so each operand has one value
in either order.

```c filename=order.c
static int id(int a) { return a; }
static void see(int *x, float *y, float *z) { }
int f(void) {
    int x = 7;
    float y = 3.0f;
    float z = 0.0f / 0.0f;
    int r = 0;
    int i;
    for (i = 0; i < 2; i++) {
        if (i == 1) {
            r = x / 2 + id(2);
            r = r * 10 + ((x < 3 ? 4 : 5) + id(2));
            r = r * 10 + (int)(y / 2.0f * 4.0f + id(2));
            r = r * 10 + ((z == z) + id(2));
        }
        see(&x, &y, &z);
    }
    return r;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 5782; }
```

```expect
pass
```
