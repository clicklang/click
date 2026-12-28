# An open position is not an undefined one

`&q->a + i` is defined where `i` is 0 or 1, so its definedness is not refuted.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
int f(struct i2 *q, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct i2* q, int32 i) {
    ensures not defined(&q->a + i);
}
```

```expect
fail: ensures not defined((&(q->a) + i))
```
