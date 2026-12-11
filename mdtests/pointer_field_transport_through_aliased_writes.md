# A pointer field survives separate writes through an alias

The value written through the equal parent address is carried across the
later writes explicitly: each `preserve` crosses one store that a separation
fact shows misses `p->right`. The Linux rotation pattern still writes the
other node and then the parent tag.

```c filename=alias-frame.c
struct node { uint64 tag; struct node *right; struct node *left; };
void alias_frame(struct node *p, struct node *n, struct node *g) {
    struct node *parent = g->left;
    parent->right = 0;
    n->left = parent;
    parent->tag = 0;
    return;
}
```

```click
verifying "alias-frame.c";
void alias_frame(struct node *p, struct node *n, struct node *g) {
    owns *p;
    owns *n;
    owns *g;
    requires g->left == p;
    ensures p->right == 0;
} by {
    step(); step(); step();
    let stored = statement(1).exit;
    step(); step();
    have separate(memory(n->left), memory(p->right)) by close();
    have separate(statement(2).footprint, at(stored, memory(p->right))) by close();
    have at(statement(3).entry, p->right) == at(stored, p->right) by {
        preserve(at(stored, memory(p->right)), statement(2));
    }
    have separate(statement(3).footprint, at(statement(3).entry, memory(p->right))) by close();
    have p->right == at(statement(3).entry, p->right) by {
        preserve(at(statement(3).entry, memory(p->right)), statement(3));
    }
    have p->right == 0 by close();
    step_until(function.exit); close();
}
```

```expect
pass
```
