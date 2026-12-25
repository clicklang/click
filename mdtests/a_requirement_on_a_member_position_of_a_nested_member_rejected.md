# A nested member's position is not a contradiction

`y == &n->m.b + i` holds where `i` is 0 or 1.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
int f(struct outer *n, int *y, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct outer* n, int32* y, int32 i) {
    requires y == &n->m.b + i;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
