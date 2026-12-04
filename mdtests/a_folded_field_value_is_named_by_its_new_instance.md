# A field value a fold moves is named by the instance that holds it

`touch` returns `cell` with a fresh model, which a refusal spells
`cell.model`. The fold then builds `wrapped` from that value and consumes
`cell`, so `cell.model` names nothing any more. The value is introduced into
`wrapped` at the fold, and a refused goal about it spells it `wrapped.model`,
not as an unnamed placeholder.

```c filename=a_folded_field_value_is_named_by_its_new_instance.c
struct cell { int v; };
void touch(struct cell *c) { }
void probe(struct cell *c) { touch(c); }
```

```click
verifying "a_folded_field_value_is_named_by_its_new_instance.c";
spec enum Shape { Leaf, Node(int32), }
resource cell_at(c: struct cell*) {
    field model: Shape;
    owns c->v;
}
resource wrap_at(c: struct cell*) {
    field model: Shape;
    owns inner: cell_at(c);
    fact inner.model == model;
}
void touch(struct cell* c) {
    owns cell: cell_at(c);
}
void probe(struct cell* c) {
    owns cell: cell_at(c);
    ensures 1 == 1;
} by {
    step();
    let wrapped = fold(wrap_at(c), { model: cell.model, inner: cell });
    have wrapped.model == Shape::Leaf by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: goal: wrapped.model == Shape::Leaf
```
