# A computed subscript past its dimension is refused

With `k == 1` the subscript `k + 3` is 4, which is past the second dimension.

```c filename=grid.c
struct grid { int m[2][4]; };
int zero(struct grid *s) { return 0; }
```

```click
resource shifted(s: struct grid*, k: int32) {
    owns s->m;
    fact 0 <= k and k < 2;
    fact s->m[1][k + 3] == 0;
}

verifying "grid.c";

int32 zero(struct grid* s) {
    ensures result == 0;
}
```

```expect
fail: resource `shifted` fact reads `s->m[1][(k + 3)]` without a covering contained memory resource
```
