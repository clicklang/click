# A folded instance is named at the author's mark after it

`let l = fold(box(child), { tag: 1 })` is a proof step that produces `l`: the
fold introduces it by a mint of its own. No program point names that mint,
but the author's `mark before;` after the fold does, since its state still
holds the folded instance. After `touch` consumes `l`, a fact about it raises
as `at(before, l)`, the form the author writes, and lowers back to the same
fact.

```c filename=named.c
struct node { struct node *next; };
void touch(struct node *child) {}
void caller(struct node *child, int *slot) { touch(child); }
```

```click
verifying "named.c";
resource box(p: struct node*) {
    field tag: int32;
    owns p->next;
}
void touch(struct node* child) {
    consumes b: box(child);
    produces c: box(child);
} by {
    unfold(b);
    let c = fold(box(child), { tag: 0 });
}
void caller(struct node* child, int32* slot) {
    consumes b: box(child);
    owns *slot;
    produces c: box(child);
} by {
    unfold(b);
    let l = fold(box(child), { tag: 1 });
    mark before;
    have separate(l, memory(*slot)) by { close(); }
    let { c: c } = step(touch, { b: l });
    have separate(at(before, l), memory(*slot)) by { close(); }
}
```

```expect
pass
```
