# A wide read through a pointer read from a call-result alias reads the held word

```c filename=wide_loaded.c
struct node {
    unsigned long color;
    struct node *right;
    struct node *left;
} __attribute__((aligned(sizeof(long))));
struct node *same(struct node *n) { return n; }
int h(struct node *p, struct node *g) {
    struct node *gp = same(p);
    struct node *t = gp->right;
    if (t && !(t->color & 1)) return 1;
    return 0;
}
```

```click
verifying "wide_loaded.c";

struct node* same(struct node* n) {
    ensures result == n;
}

int h(struct node* p, struct node* g) {
    owns p->right;
    owns g->left;
    owns p->right->color;
    owns p->right->right;
    owns p->right->left;
    requires p->right != 0;
    requires (p->right->color & 1) == 1;
    ensures result == 0;
} by {
    step_until(function.exit);
}
```

```expect
pass
```
