# Resource facts may read owned cells through subscripts and addresses

These facts read only what their bodies own: every subscript of `s->m` stays
in its dimension, and the body owns the pointer that `&(*pp)[1]` loads.

```c filename=owned_reads.c
struct grid { int m[2][4]; int tail; };

int corner(struct grid *s) { return s->m[1][3]; }
int same(int **pp, int *x) { return *pp + 1 == x; }
```

```click
resource zero_grid(s: struct grid*, row: int32) {
    owns s->m;
    fact 0 <= row and row < 2;
    fact s->m[1][3] == 0;
    fact s->m[row][3] == 0;
}
resource link(pp: int32**, x: int32*) {
    owns *pp;
    fact &(*pp)[1] == x;
}

verifying "owned_reads.c";

int32 corner(struct grid *s) {
    owns zero_grid(s, 0);
    ensures result == 0;
} by {
    unfold(zero_grid(s, 0));
    step_until(function.exit);
    fold(zero_grid(s, 0));
    close();
}

int32 same(int32 **pp, int32 *x) {
    owns link(pp, x);
    views (*pp)[0..2];
    ensures result == 1;
} by {
    unfold(link(pp, x));
    step_until(function.exit);
    fold(link(pp, x));
    close();
}
```

```expect
pass
```
