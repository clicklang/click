# A proved `is_a` fact types a fold's pointer field

`Link::To` takes a `struct rb_node*`, so a fold of `right_link(parent)` needs
evidence that its payload points to a `struct rb_node`. Opening
`typed_right(cid)` gives that evidence for `cid->rb_right` as it was read on
entry. After the store to `cid->pc`, the read `parent->rb_right` is a new
read, so the proof states `is_a<struct rb_node>(parent->rb_right)` itself,
rewriting `parent` to `cid`. The fold then accepts `parent->rb_right` as the
field's value: a proved `is_a` fact is type evidence for its pointer. Before,
only a pointer already carrying evidence was, and the fold refused with
"algebraic initializer must denote one symbolic value" unless the proof also
stated `parent->rb_right == cid->rb_right`.

```c filename=a_proved_is_a_fact_types_a_fold_field.c
struct rb_node { unsigned long pc; struct rb_node *rb_right; struct rb_node *rb_left; };
void k(struct rb_node *cid, struct rb_node *parent) { cid->pc = 0; }
```

```click
verifying "a_proved_is_a_fact_types_a_fold_field.c";
spec enum Link { To(struct rb_node*), }
function valid(p: struct rb_node*) -> int32 { 1 }
resource typed_right(p: struct rb_node*) {
    field model: int;
    owns p->rb_right;
    fact valid(p->rb_right) == 1;
}
resource right_link(p: struct rb_node*) {
    field link: Link;
    match link { Link::To(child) => {
            owns p->rb_right;
            fact p->rb_right == child;
        }, }
}
void k(struct rb_node* cid, struct rb_node* parent) {
    consumes held: typed_right(cid);
    owns cid->pc;
    requires parent == cid;
    produces out: right_link(parent);
    ensures cid->pc == 0;
} by {
    unfold(held);
    step_until(function.exit);
    have is_a<struct rb_node>(parent->rb_right) by { rewrite(parent, cid); close(); }
    let out = fold(right_link(parent), { link: Link::To(parent->rb_right) });
}
```

```expect
pass
```
