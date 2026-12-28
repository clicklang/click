# Subtracting an index does not contradict a member's position

`y == &q->b - i` holds where `i` is 0 or -1.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
int f(struct i2 *q, int *y, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct i2* q, int32* y, int32 i) {
    requires y == &q->b - i;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
