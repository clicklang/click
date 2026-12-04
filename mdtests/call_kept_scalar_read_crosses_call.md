# A scalar read of memory the caller keeps owning crosses a call

`change` borrows a `links` instance at `p`. The caller keeps owning
`node->right->word` outside that transfer, so the call cannot have written
it. The read of `child->word` after the call is the same read as at entry,
although `child` is itself a read of `node->right` and the call's write set
shares no separating fact with it: the call's edge records the member the
caller kept. This is the scalar counterpart of
`call_kept_frame_read_crosses_call.md`.

```c filename=r.c
struct node { unsigned long word; struct node *right; };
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
    owns node->right->word;
    requires node->right != 0;
    requires node->right->word == 5;
    owns l: links(p);
    ensures node->right->word == 5;
}
```

```expect
pass
```
