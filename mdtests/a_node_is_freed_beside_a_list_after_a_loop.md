# A node is freed beside a non-empty list after a loop

A loop lets the C read the first node of a list that is not empty. The list owns
that node, so it is not the separate node `y`, and freeing `y` leaves it alone.

```c filename=t.c
struct node { struct node *next; int v; };
void free(void *p);
void dropn(struct node *n);
void dropl(struct node *p);
int by_call(struct node *y, struct node *v) {
    int i = 0;
    while (i < 2) { i = i + 1; }
    dropn(y);
    dropl(v);
    return 0;
}
int here(struct node *y, struct node *v) {
    int i = 0;
    while (i < 2) { i = i + 1; }
    free(y);
    dropl(v);
    return 0;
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
resource one(n: struct node*) {
    owns allocation(n, sizeof(struct node));
    owns *n;
    fact n != 0;
}
extern void dropn(struct node* n) { consumes one(n); }
extern void dropl(struct node* p) { consumes z: list_at(p); }
int32 by_call(struct node* y, struct node* v) {
    consumes kv: list_at(v);
    consumes one(y);
    requires v != 0;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= 2; decreases 2 - i; }
    step_until(statement(3).entry);
    step(dropl, { z: kv });
    step_until(function.exit);
    close();
}
int32 here(struct node* y, struct node* v) {
    consumes kv: list_at(v);
    consumes one(y);
    requires v != 0;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= 2; decreases 2 - i; }
    step_until(statement(2).entry);
    unfold(one(y));
    step_until(statement(3).entry);
    step(dropl, { z: kv });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
