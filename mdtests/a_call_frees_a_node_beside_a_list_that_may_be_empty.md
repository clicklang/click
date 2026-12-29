# A call frees a node beside a list that may be empty

The list owns everything its definition names, so the node the call frees is
apart from it, whether or not the list is empty.

```c filename=t.c
struct node { struct node *next; int v; };
void dropn(struct node *n);
void dropl(struct node *p);
int f(struct node *y, struct node *v) {
    dropn(y);
    dropl(v);
    return 0;
}
```

```click
verifying "t.c";
resource one(n: struct node*) {
    owns allocation(n, sizeof(struct node));
    owns *n;
    fact n != 0;
}
resource list_at(p: struct node*) {
    if p != 0 {
        owns *p;
        owns allocation(p, sizeof(struct node));
        owns list_at(p->next);
    }
}
extern void dropn(struct node* n) { consumes one(n); }
extern void dropl(struct node* p) { consumes list_at(p); }
int32 f(struct node* y, struct node* v) {
    consumes list_at(v);
    consumes one(y);
    ensures result == 0;
}
```

```expect
pass
```
