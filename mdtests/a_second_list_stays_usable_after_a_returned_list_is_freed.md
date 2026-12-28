# A second list stays usable after a returned list is freed

`k` is `p`. The list at `r` is another one, and is still held.

```c filename=t.c
struct node { struct node *next; int v; };
struct node *same(struct node *p);
void drop(struct node *p);
int f(struct node *p, struct node *r) {
    struct node *k = same(p);
    drop(k);
    drop(r);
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
extern struct node* same(struct node* p) {
    consumes x: list_at(p);
    produces kept: list_at(result);
    ensures result == p;
}
extern void drop(struct node* p) {
    consumes x: list_at(p);
}
int32 f(struct node* p, struct node* r) {
    consumes x: list_at(p);
    consumes y: list_at(r);
    requires p != 0;
    requires r != 0;
    ensures 0 == 0;
} by {
    step();
    let { kept: kept } = step(same, { x: x });
    step();
    step(drop, { x: kept });
    step(drop, { x: y });
    step_until(function.exit);
    close();
}
```
```expect
pass
```
