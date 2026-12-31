# A symbolic pointer match keeps its pattern bindings

The resource hides the constructor of its model. Changing the name of
the bound pointer preserves the value of the match.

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
    have (match old(c.model) { Model::At(o) => o })
        == (match old(c.model) { Model::At(k) => k }) by { deduce(); }
    have (match old(c.model) { Model::At(p) => program::p })
        == (match old(c.model) { Model::At(k) => p }) by { deduce(); }
    unfold(c);
    step();
    let c = fold(cell(p), { model: old(c.model) });
    step();
    close();
}
```

```expect
pass
```
