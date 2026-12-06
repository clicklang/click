# A pointer equality rewrites the argument of `is_a`

`is_a<T>(p)` holds or fails with the value of `p`, so `rewrite` replaces its
argument by an equal pointer, as it does inside any other fact. Opening
`typed_right(cid)` gives `is_a<struct rb_node>(cid->rb_right)`. With
`parent == cid`, `rewrite(parent->rb_right, cid->rb_right)` turns the goal
`is_a<struct rb_node>(parent->rb_right)` into that fact. Before, `rewrite`
refused any goal that was an `is_a` with "pointer value rewrite exceeded its
supported scope".

```c filename=a_pointer_equality_rewrites_the_argument_of_is_a.c
struct rb_node { unsigned long pc; struct rb_node *rb_right; struct rb_node *rb_left; };
void k(struct rb_node *cid, struct rb_node *parent) { }
```

```click
verifying "a_pointer_equality_rewrites_the_argument_of_is_a.c";
function valid(p: struct rb_node*) -> int32 { 1 }
resource typed_right(p: struct rb_node*) {
    field model: int;
    owns p->rb_right;
    fact valid(p->rb_right) == 1;
}
void k(struct rb_node* cid, struct rb_node* parent) {
    owns held: typed_right(cid);
    requires parent == cid;
    ensures held.model == old(held.model);
} by {
    unfold(held);
    step_until(function.exit);
    have parent->rb_right == cid->rb_right by close();
    have is_a<struct rb_node>(parent->rb_right) by {
        rewrite(parent->rb_right, cid->rb_right);
        close();
    }
    let held = fold(typed_right(cid), { model: old(held.model) });
}
```

```expect
pass
```
