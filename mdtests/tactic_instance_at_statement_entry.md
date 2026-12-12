# The next statement records the instance a tactic produced

`retag` consumes and replaces `b` without running C. The entry to the call
of `touch` records that replacement. After the call consumes it,
`at(statement(0).entry, b)` still names the instance that `retag` produced.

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
    have separate(b, memory(*slot)) by { close(); }
    let { c: c } = step(touch, { b: b });
    have separate(at(statement(0).entry, b), memory(*slot)) by { close(); }
}
```

```expect
pass
```
