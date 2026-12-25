# A separation of a held list survives writes to other cells

The list's `match` arm is chosen by its model, and the rest of the list is read
from `p->next`, which the list owns. No write outside it can change what it
covers while it is held folded, so `h` can be called after the write.

```c filename=a_separation_of_a_held_list_survives_writes_to_other_cells.c
struct node { int val; struct node *next; };
void h(struct node *p, int *y) { }
void f(struct node *p, int *y, int *z) {
    int i;
    i = 1;
    *z = 1;
    h(p, y);
}
```

```click
verifying "a_separation_of_a_held_list_survives_writes_to_other_cells.c";

spec enum Chain {
    Nil,
    Cons(int32, Chain),
}

resource list(p: struct node*) {
    field model: Chain;
    match model {
        Chain::Nil => {
            fact p == 0;
        },
        Chain::Cons(x, rest) => {
            owns p->val;
            owns p->next;
            owns tail: list(p->next);
            fact p != 0;
            fact p->val == x;
            fact tail.model == rest;
        },
    }
}

void h(struct node* p, int32* y) {
    owns t: list(p);
    requires separate(t, memory(*y));
} by {
    step_until(function.exit);
    close();
}

void f(struct node* p, int32* y, int32* z) {
    owns t: list(p);
    owns *z;
    requires separate(t, memory(*y));
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
