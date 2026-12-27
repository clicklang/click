# A resource may view a cell beside other owners

The contract owns another field of the struct and another struct's pointer.
Neither is the cell the resource views.

```c filename=a_resource_may_view_a_cell_beside_other_owners.c
struct box { int *p; int v; };
void f(struct box *b, struct box *e, int *y) { b->v = 2; e->p = y; }
```

```click
verifying "a_resource_may_view_a_cell_beside_other_owners.c";

resource ind(b: struct box*) { let q: int32* where b->p == q; views b->p; owns q[0..1]; }

void f(struct box* b, struct box* e, int32* y) {
    requires aligned(b, 8);
    requires aligned(e, 8);
    owns b->v;
    owns e->p;
    owns ind(b);
    ensures b->v == 2;
}
```

```expect
pass
```
