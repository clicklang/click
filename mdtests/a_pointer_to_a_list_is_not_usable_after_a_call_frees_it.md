# a pointer to a list is not usable after a call frees it

`drop` takes the list folded and gives nothing back, so it may have freed the
first node, which is where `q` points. Whether the list has a first node is
not known from the fold alone, so the call frees no definite block. An
optimizing compiler may take `q == m` as false while the two share an address.

```c filename=t.c
#include <stdlib.h>
struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q) {
    drop(p);
    struct node *m = malloc(sizeof(struct node));
    if (m == 0) return 7;
    struct node *t = q;
    if (q == m) t = m;
    m->v = 1;
    if (q == m) t->v = 7;
    else m->v = 7;
    int x = m->v;
    free(m);
    return x;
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
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures result == 7; } by { step(drop, { x: x }); }
```
```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
