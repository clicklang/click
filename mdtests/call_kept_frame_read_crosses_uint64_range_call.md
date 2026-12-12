# A read of memory the caller keeps owning crosses a call over a `uint64` range

`change` may write `slot[0..n]` with a `uint64` count. No fact separates
that range from `child->right`, but the caller keeps owning
`node->right->right` outside the transfer, so the read of `child->right`
after the call is the same read as before it.

```c filename=r64.c
struct node { struct node *left; struct node *right; };
void change(struct node **slot, unsigned long n, struct node *v) { if (n) *slot = v; }
void f(struct node *node, struct node **root, unsigned long n) {
    struct node *child = node->right;
    change(root, n, child);
}
```

```click
verifying "r64.c";

void change(struct node** slot, uint64 n, struct node* v) {
    owns slot[0..n];
    ensures 1 == 1;
}

void f(struct node* node, struct node** root, uint64 n) {
    owns node->right;
    owns node->right->right;
    owns root[0..n];
    requires node->right != 0;
    ensures 1 == 1;
} by {
    step();
    step();
    step();
    have child->right == at(statement(0).region(1).entry, child->right);
    step();
    close();
}
```

```expect
pass
```
