# A contract may not own a cell its resource views

`ind(b)` keeps `b->p` unchanged while it is held folded, so no caller has the
right to write that cell too. With both, the store would move the resource onto
`*y`, and `g` would take the two for separate. `f` returns 0.

```c filename=a_contract_may_not_own_a_cell_its_resource_views.c
struct box { int *p; int v; };
int g(struct box *b, int *y) { int a = b->p[0]; *y = 5; return b->p[0] == a; }
int f(struct box *b, int *y) { b->p = y; *y = 1; return g(b, y); }
```

```click
verifying "a_contract_may_not_own_a_cell_its_resource_views.c";

resource ind(b: struct box*) { let q: int32* where b->p == q; views b->p; owns q[0..1]; }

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
fail: the contract's `views` clause overlaps its own `owns` clause
```
