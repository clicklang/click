# A contract may not own a cell a nested resource views

The view lies one resource down, in the second of two instances of one family.

```c filename=a_contract_may_not_own_a_cell_a_nested_resource_views.c
struct box { int *p; int v; };
void f(struct box *b, struct box *e, int *y) { b->p = y; }
```

```click
verifying "a_contract_may_not_own_a_cell_a_nested_resource_views.c";

resource ind(b: struct box*) { let q: int32* where b->p == q; views b->p; owns q[0..1]; }
resource pair(b: struct box*, e: struct box*) { owns ind(b); owns ind(e); }

void f(struct box* b, struct box* e, int32* y) {
    requires aligned(b, 8);
    requires aligned(e, 8);
    owns b->p;
    owns pair(b, e);
}
```

```expect
fail: the contract's `views` clause overlaps its own `owns` clause
```
