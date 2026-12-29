# A contract may not own a cell its resource views inside another

The owner of `b->p` is folded as well. `setp` may store any pointer there, so
`ind(b)` would describe other cells after the call.

```c filename=a_contract_may_not_own_a_cell_its_resource_views_inside_another.c
struct box { int *p; int v; };
void setp(struct box *b, int *y);
void f(struct box *b, int *y) { setp(b, y); }
```

```click
verifying "a_contract_may_not_own_a_cell_its_resource_views_inside_another.c";

resource cell(b: struct box*) { owns b->p; }
resource ind(b: struct box*) { let q: int32* where b->p == q; views b->p; owns q[0..1]; }

extern void setp(struct box* b, int32* y) {
    requires aligned(b, 8);
    owns cell(b);
}

void f(struct box* b, int32* y) {
    requires aligned(b, 8);
    owns cell(b);
    owns ind(b);
}
```

```expect
fail: the contract's `views` clause overlaps its own `owns` clause
```
