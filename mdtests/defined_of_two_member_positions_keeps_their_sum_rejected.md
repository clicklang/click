# A second index can leave the array member

`n->t + 3` is one past the end, so `(n->t + 3) + 1` is undefined.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
int f(struct outer *n, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct outer* n, int32 i) {
    requires defined(n->t + i);
    ensures defined((n->t + i) + 1);
}
```

```expect
fail: ensures defined((n->t + i + 1))
```
