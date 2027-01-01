# A pointer to a list is not usable after a call empties the box that holds it

The box owns the list its cell points to. `clear` takes the box and gives back only
the cell, so `k`, the old first node, may point to a freed block afterwards.

```c filename=t.c
struct node { struct node *next; int v; };
struct box { struct node *head; };
void clear(struct box *h);
int f(struct box *h, struct node *r) {
    struct node *k = h->head;
    clear(h);
    return k == r;
}
```

```click
verifying "t.c";

spec enum Links { Nil, Cons(Links) }

resource list_at(p: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == 0; },
        Links::Cons(rest_model) => {
            owns allocation(p, sizeof(struct node));
            owns *p;
            owns rest: list_at(p->next);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}

resource holder(h: struct box*) {
    field model: Links;
    owns h->head;
    owns l: list_at(h->head);
    fact l.model == model;
}

extern void clear(struct box* h) {
    consumes x: holder(h);
    produces h->head;
}

int32 f(struct box* h, struct node* r) {
    consumes x: holder(h);
    produces h->head;
    ensures 0 == 0;
} by {
    step();
    step();
    step(clear, { x: x });
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
