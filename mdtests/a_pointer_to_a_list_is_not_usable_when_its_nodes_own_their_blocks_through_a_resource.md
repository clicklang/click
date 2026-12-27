# A pointer to a list is not usable when its nodes own their blocks through a resource

The first node's allocation is inside `blk(p)`, which the list owns at `p`.

```c filename=t.c
struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q) { drop(p); return q == 0; }
```
```click
verifying "t.c";
resource blk(p: struct node*) { owns allocation(p, sizeof(struct node)); }
spec enum Links { Nil, Cons(Links) }
resource list_at(p: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == 0; },
        Links::Cons(rest_model) => {
            owns blk(p);
            owns *p;
            owns rest: list_at(p->next);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0;
} by {
    step(drop, { x: x }); step_until(function.exit); close(); }
```
```expect
fail: use of a pointer into a freed allocation
```
