# A scalar the caller keeps owning keeps its stored value across a call

`change` borrows a `links` instance at `p`. The caller keeps owning
`node->right->word` outside that transfer, so the call cannot have written
it. `child` is itself a read of `node->right`, so the word's cell is not one
the call's write set is shown separate from: the call drops its cached
value, and its edge records the member the caller kept. The read of
`child->word` after the call is the read before it, which reads the stored
`5`.

This is the shape of the `__rb_change_child` call in
`__rb_rotate_set_parents` in
`examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click`, which
stores `old->__rb_parent_color` before the call and states it after.

```c filename=r.c
struct node { unsigned long word; struct node *right; };
void change(struct node *parent) { (void)parent; }
void f(struct node *node, struct node *p) {
    struct node *child = node->right;
    child->word = 5;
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
    owns node->right->word;
    requires node->right != 0;
    owns l: links(p);
    ensures node->right->word == 5;
}
```

```expect
pass
```
