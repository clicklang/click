# Two returned addresses of locals are not known to differ

GCC makes both null, so they are equal.

```c filename=t.c
static int *g(void) {
    int v = 3;
    return &v;
}

void two(int **a, int **b) {
    *a = g();
    *b = g();
}
```

```click
verifying "t.c";

void two(int32** a, int32** b) {
    owns a[0..1];
    owns b[0..1];
    ensures a[0] != b[0];
}
```

```expect
fail: unclosed goal
```
