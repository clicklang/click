# A read of memory the caller keeps owning crosses a call

`change` borrows a `links` instance at `p`. The caller keeps owning
`node->right->right` outside that transfer, so the call cannot have written
it. The read of `child->right` after the call is the same read as before it,
although `child` is itself a read of `node->right` and the call's write set
shares no separating fact with it. The call's edge records the member the
caller kept, and the read after the call is equal to the read before it.

This is the shape of the `__rb_change_child` calls in
`examples/rbtree/rbtree-erase/rbtree_erase_augmented.click`.

```c filename=r.c
struct node { struct node *right; struct node *left; };
void change(struct node *parent) { (void)parent; }
void f(struct node *node, struct node *p) {
    struct node *child = node->right;
    change(p);
}
```

```click
verifying "r.c";

resource links(parent: struct node*) {
    field count: int32;
    owns parent[0..count];
}

void change(struct node* parent) {
    owns l: links(parent);
}

void f(struct node* node, struct node* p) {
    owns node->right;
    owns node->right->right;
    owns l: links(p);
    requires node->right != 0;
    ensures 1 == 1;
} by {
    step_until(statement(1).entry);
    mark before;
    step();
    have child->right == at(before, child->right);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
