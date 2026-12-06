# A `match` whose arms produce a pointer is refused as unsupported

A `match` over a model field that is not yet a known constructor lowers to a
retained match term. Its arms may produce an integer, a float or a `Bool`;
an arm that produces a pointer is not supported yet, and the refusal says
so rather than reporting that evaluation found no single path. The same
`match` with an `int32` payload lowers.

```c filename=match_pointer_arm.c
struct node { int word; };
void stamp(struct node *p) { p->word = 7; }
```

```click
verifying "match_pointer_arm.c";

spec enum Model { At(struct node*) }

resource cell(p: struct node*) {
    field model: Model;
    owns p->word;
}

void stamp(struct node* p) {
    owns c: cell(p);
    ensures c.model == old(c.model);
} by {
    have (match old(c.model) { Model::At(o) => o }) == (match old(c.model) { Model::At(k) => k }) by { deduce(); }
    unfold(c);
    step();
    let c = fold(cell(p), { model: old(c.model) });
    step();
    close();
}
```

```expect
fail: a `match` whose arms produce a pointer is not supported yet when the matched value is not a known constructor
```
