# A resource fact computes an array subscript

A fact may read an owned two-dimensional array at a computed subscript when the
earlier facts keep that subscript inside its own dimension.

```c filename=grid.c
struct grid { int m[2][4]; };
int zero(struct grid *s) { return 0; }
```

```click
resource shifted(s: struct grid*, k: int32) {
    owns s->m;
    fact 0 <= k and k < 2;
    fact s->m[1][k + 2] == 0;
}

resource mirrored(s: struct grid*, k: int32) {
    owns s->m;
    fact 0 <= k and k < 2;
    fact s->m[1 - k][1] == 0;
}

verifying "grid.c";

int32 zero(struct grid* s) {
    ensures result == 0;
}
```

```expect
pass
```
