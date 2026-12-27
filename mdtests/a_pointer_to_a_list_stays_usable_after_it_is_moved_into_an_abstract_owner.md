# A pointer to a list stays usable after it is moved into an abstract owner

`moves_in` says that `put` hands the list over as it is, so nothing is freed.

```c filename=t.c
struct node { struct node *next; int v; };
void put(struct node *p);
int f(struct node *p, struct node *q) {
    put(p);
    return p == q;
}
```
```click
verifying "t.c";

resource list(p: struct node*) {
    if p != 0 {
        owns allocation(p, sizeof(struct node));
        owns *p;
        owns list(p->next);
    }
}

abstract resource kept(p: struct node*);

extern void put(struct node* p) {
    moves_in list(p);
    produces kept(p);
}

int32 f(struct node* p, struct node* q) {
    consumes list(p);
    produces kept(p);
    ensures 0 == 0;
}
```
```expect
pass
```
