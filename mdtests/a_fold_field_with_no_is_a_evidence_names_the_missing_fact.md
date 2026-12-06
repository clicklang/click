# A fold field with no `is_a` evidence names the missing fact

`Link::To` takes a `struct rb_node*`. Here nothing shows that
`parent->rb_right`, read after the store to `cid->pc`, points to a
`struct rb_node`, so the fold refuses it. The refusal names the `is_a` fact
the field needs. Before, every evaluation path of the field was dropped
silently, and the fold said only "algebraic initializer must denote one
symbolic value".

```c filename=a_fold_field_with_no_is_a_evidence_names_the_missing_fact.c
struct rb_node { unsigned long pc; struct rb_node *rb_right; struct rb_node *rb_left; };
void k(struct rb_node *cid, struct rb_node *parent) { cid->pc = 0; }
```

```click
verifying "a_fold_field_with_no_is_a_evidence_names_the_missing_fact.c";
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
    let out = fold(right_link(parent), { link: Link::To(parent->rb_right) });
}
```

```expect
fail: algebraic initializer passes a pointer argument not shown to satisfy `is_a<struct rb_node>`
```
