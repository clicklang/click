# An operand may compute anything from a local a loop addresses later

The call leaves `x`, `y` and the NaN `z` unchanged, so each operand has one value
in either order.

```c filename=order.c
static int id(int a) { return a; }
static void see(int *x, float *y, float *z) { }
void f(int *r) {
    int x = 7;
    float y = 3.0f;
    float z = 0.0f / 0.0f;
    int i;
    for (i = 0; i < 2; i++) {
        if (i == 1) {
            r[0] = x / 2 + id(2);
            r[1] = x % 4 + id(2);
            r[2] = (x < 3) + id(2);
            r[3] = !x + id(2);
            r[4] = ~x + id(2);
            r[5] = (x ? 4 : 5) + id(2);
            r[6] = (x && 1) + id(2);
            r[7] = (int)((double)x * 2.0) + id(2);
            r[8] = (int)(y / 2.0f * 4.0f) + id(2);
            r[9] = (z == z) + id(2);
        }
        see(&x, &y, &z);
    }
}
```

```click
verifying "order.c";
void f(int *r) {
    owns r[0..10];
    ensures r[0] == 5 and r[1] == 5 and r[2] == 2 and r[3] == 2 and r[4] == -6 and r[5] == 6 and r[6] == 3 and r[7] == 16 and r[8] == 8 and r[9] == 2;
}
```

```expect
pass
```
