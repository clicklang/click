# A `uint64` index does not contradict a member's position

The position is stated for the unsigned value of `u`.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
int f(struct i2 *q, int *y, unsigned long u) { return 0; }
```

```click
verifying "run.c";

int32 f(struct i2* q, int32* y, uint64 u) {
    requires y == &q->b + u;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
