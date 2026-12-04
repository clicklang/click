# A rewritten field read is named as its rewritten source lowers

After `rewrite(node, identity)`, the read `node->left` moves to the address
`identity + 8`. It must name the version that lowering gives the written
`identity->left` at the same point, so that `rewrite(identity->left, ..)`
finds it. The loop before the store makes the two selections differ: the
moved read was named at the loop head, a different read from the one
`identity->left` lowers to. This
is the pattern of the rbtree flip boundary (`rewrite(node, identity)` and then
`rewrite(identity->rb_left, ..)`).

```c filename=a_rewritten_field_read_is_named_as_its_rewritten_source_lowers.c
struct node { unsigned long color; struct node *left; };
void paint(struct node *node, struct node *identity, int a[], int n) {
    for (int i = 0; i < n; i++) {
        a[i] = 1;
    }
    node->color = 1;
}
```

```click
verifying "a_rewritten_field_read_is_named_as_its_rewritten_source_lowers.c";
void paint(struct node* node, struct node* identity, int32 a[], int32 n) {
    requires 0 < n;
    requires n <= 1073741823;
    requires node == identity;
    owns identity->color;
    owns identity->left;
    owns a[0..n];
    requires identity->left != identity;
    ensures node->left != identity;
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i;
        invariant i <= n;
        owns a[0..n];
        initialize by { close(); }
        maintain by {
            step();
            step();
        }
    }
    step();
    have identity->left == old(identity->left) by close();
    have node->left != identity by {
        rewrite(node, identity);
        rewrite(identity->left, old(identity->left));
        close();
    }
    step();
    close();
}
```

```expect
pass
```
