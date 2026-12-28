# A pointer to a list is not usable after a call returns an empty list

The list the call gives back is empty, so it cannot own the first node.

```c filename=t.c
struct node { struct node *next; int v; };
struct node *clear(struct node *p);
int f(struct node *p, struct node *q) {
    struct node *k = clear(p);
    return q == 0;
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
extern struct node* clear(struct node* p) {
    consumes x: list_at(p);
    produces kept: list_at(result);
    ensures result == 0;
}
int32 f(struct node* p, struct node* q) {
    consumes x: list_at(p);
    requires q == p;
    requires p != 0;
    ensures 0 == 0;
} by {
    step();
    let { kept: kept } = step(clear, { x: x });
    unfold(kept);
    step_until(function.exit);
    close();
}
```
```expect
fail: use of a pointer into a freed allocation
```
