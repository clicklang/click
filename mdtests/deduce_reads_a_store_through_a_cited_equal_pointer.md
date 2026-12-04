# `deduce` reads a store through a cited equal pointer

`put` stores `v` through `id`. The read `id->pc` names that store, so it
lowers to `v`. The read `parent->pc` is through a different pointer, and the
assumption-free memory walk does not use `parent == id`, so it stays a read.
`deduce(parent == id)` rewrites `parent` to `id` by the cited equality, which
names the store, and closes `v == v`. Its expansion is
`{ rewrite(parent, id); close(); }`.

This is the shape of
`examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click:274`,
where the cited equality is `at(before_inner_stores, gparent->rb_right) == parent`
and the read is the unsigned `parent->__rb_parent_color`.

```c filename=store_alias_u64.c
struct node { unsigned long pc; };
void put(struct node *parent, struct node *id, unsigned long v) {
    id->pc = v;
}
```

```click
verifying "store_alias_u64.c";
void put(struct node *parent, struct node *id, uint64 v) {
    owns id->pc;
    requires parent == id;
    ensures 1 == 1;
} by {
    step();
    have parent->pc == v by deduce(parent == id);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
