# A resource whose cells moved onto an owner is not lent apart from it

`ind(b)` only views the pointer its cells are found through. The store points
it at `*y`, which the caller owns separately, so the call may not assume that
the two are apart. `f` returns 0 here.

```c filename=a_resource_whose_cells_moved_onto_an_owner_is_not_lent_apart.c
struct box { int *p; int v; };
int g(struct box *b, int *y) { int a = b->p[0]; *y = 5; return b->p[0] == a; }
int f(struct box *b, int *y) { b->p = y; *y = 1; return g(b, y); }
```

```click
verifying "a_resource_whose_cells_moved_onto_an_owner_is_not_lent_apart.c";

resource ind(b: struct box*) { views b->p; owns b->p[0..1]; }

int32 g(struct box* b, int32* y) {
    requires aligned(b, 8);
    views ind(b);
    owns *y;
    ensures result == 1;
} by {
    unfold(ind(b));
    step();
    step();
    step_until(function.exit);
    close();
}

int32 f(struct box* b, int32* y) {
    requires aligned(b, 8);
    owns b->p;
    owns ind(b);
    owns *y;
    ensures result == 1;
}
```

```expect
fail: A required resource overlaps a live borrow.
```
