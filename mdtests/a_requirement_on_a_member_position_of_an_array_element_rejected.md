# A member of an array element has positions of its own

The element's index cancels: only `i` displaces `p[k].b`.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
int f(struct i2 *p, int *y, int i, int k) { return 0; }
```

```click
verifying "run.c";

int32 f(struct i2* p, int32* y, int32 i, int32 k) {
    requires y == &p[k].b + i;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
