# a pointer to a list stays usable while a call may return it

`keep` gives back a list, and its contract does not say whether it freed the
first node. Click does not refuse the comparison, which is a known gap: only a
`keep` that returns the first node makes it valid.

```c filename=t.c
struct node { struct node *next; int v; };
struct node *keep(struct node *p, int v);
struct node *f(struct node *p, struct node *q) {
    struct node *r;
    int c;
    r = keep(p, 3);
    c = p == q;
    return r;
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
extern struct node* keep(struct node* p, int32 v) { consumes x: list_at(p); produces kept: list_at(result); }
struct node* f(struct node* p, struct node* q) {
    consumes x: list_at(p);
    requires q == p;
    produces kept: list_at(result);
} by {
    step(); step();
    let { kept: kept } = step(keep, { x: x });
    step_until(function.exit);
    close();
}
```
```expect
pass
```
