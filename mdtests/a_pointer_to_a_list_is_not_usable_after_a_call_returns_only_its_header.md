# A pointer to a list is not usable after a call returns only its header

The caller held the header's allocation beside the list, so handing it back
cannot give back the first node.

```c filename=t.c
struct node { struct node *next; int v; };
struct hd { struct node *first; };
void clear(struct hd *h, struct node *p);
int f(struct hd *h, struct node *p) { struct node *q = p; clear(h, p); return q == 0; }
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
extern void clear(struct hd* h, struct node* p) { requires h != 0; requires h->first == p; consumes x: list_at(p); owns *h; owns allocation(h, sizeof(struct hd)); ensures h->first == 0; }
int32 f(struct hd* h, struct node* p) { requires h != 0; requires h->first == p; consumes x: list_at(p); owns *h; owns allocation(h, sizeof(struct hd)); requires p != 0; ensures 0 == 0;
} by {
    step(); step(); step(clear, { x: x }); step_until(function.exit); close(); }
```
```expect
fail: use of a pointer into a freed allocation
```
