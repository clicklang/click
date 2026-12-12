# A tactic's instance is named at the author's mark after it

`retag` owns `b` and gives it back, so the call consumes `b` and produces a
new instance of it. A tactic call runs no statement, so no program point
names that instance. The author's `mark before;` after the call does: its
state still holds the instance `retag` made. After `touch` consumes it, a
fact about it raises as `at(before, b)`, the form the author writes, and
lowers back to the same fact.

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
tactic retag(child: struct node*) {
    owns b: box(child);
    ensures b.tag == old(b.tag);
} by {
    unfold(b);
    fold(b);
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
    retag(child, { b: b });
    mark before;
    have separate(b, memory(*slot)) by { close(); }
    let { c: c } = step(touch, { b: b });
    have separate(at(before, b), memory(*slot)) by { close(); }
}
```

```expect
pass
```
