# Two indices do not contradict an array member's position

`y == (n->t + i) + j` holds of `i == 1` and `j == 1`.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
int f(struct outer *n, int *y, int i, int j) { return 0; }
```

```click
verifying "run.c";

int32 f(struct outer* n, int32* y, int32 i, int32 j) {
    requires y == (n->t + i) + j;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
