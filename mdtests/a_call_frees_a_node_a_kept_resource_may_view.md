# A call frees a node that a kept resource may view

`pair(v, y)` views `y` when `v` is not null. Owning the pair does not show that
the node the call frees is apart from it.

```c filename=t.c
struct node { struct node *next; int v; };
void dropn(struct node *n);
int f(struct node *y, struct node *v) {
    dropn(y);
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
resource seen(q: struct node*) { views *q; }
resource pair(p: struct node*, q: struct node*) {
    if p != 0 {
        owns *p;
        owns seen(q);
    }
}
extern void dropn(struct node* n) { consumes one(n); }
int32 f(struct node* y, struct node* v) {
    owns pair(v, y);
    consumes one(y);
    ensures result == 0;
}
```

```expect
fail: resource would remain usable after its allocation is freed
```
