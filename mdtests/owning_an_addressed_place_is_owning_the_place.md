# Owning `*(&e)` is owning the place `e`

`*(&e)` and `*&e` name the place `e` itself. Owning
`*(&node->rb)` owns the whole embedded struct, as `owns node->rb` does, so it
supplies the view of `node->rb.left` that `get_left` requires.

```c filename=embedded.c
struct rb_node { struct rb_node *left; struct rb_node *right; };
struct sized { long size; struct rb_node rb; };

struct rb_node *get_left(struct sized *node) {
    return node->rb.left;
}

struct rb_node *left_of_place(struct sized *node) {
    return get_left(node);
}

struct rb_node *left_of_addressed(struct sized *node) {
    return get_left(node);
}

struct rb_node *left_of_unparenthesized(struct sized *node) {
    return get_left(node);
}
```

```click
verifying "embedded.c";

struct rb_node *get_left(struct sized *node) {
    views node->rb.left;
    ensures result == node->rb.left;
}

struct rb_node *left_of_place(struct sized *node) {
    owns node->rb;
    ensures result == old(node->rb.left);
}

struct rb_node *left_of_addressed(struct sized *node) {
    owns *(&node->rb);
    ensures result == old(node->rb.left);
}

struct rb_node *left_of_unparenthesized(struct sized *node) {
    owns *&node->rb;
    ensures result == old(node->rb.left);
}
```

```expect
pass
```
