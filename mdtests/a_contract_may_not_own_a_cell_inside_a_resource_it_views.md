# A contract may not own a cell inside a resource it views

The cell is two resources down. Viewing `outer(b)` keeps it unchanged, so the
contract may not also own it.

```c filename=a_contract_may_not_own_a_cell_inside_a_resource_it_views.c
struct box { int *p; int v; };
void f(struct box *b) { b->v = 7; }
```

```click
verifying "a_contract_may_not_own_a_cell_inside_a_resource_it_views.c";

resource inner(b: struct box*) { owns b->v; }
resource outer(b: struct box*) { owns inner(b); }

void f(struct box* b) {
    requires aligned(b, 8);
    owns b->v;
    views outer(b);
}
```

```expect
fail: the contract's `views` clause overlaps its own `owns` clause
```
