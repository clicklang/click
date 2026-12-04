# A getter checks the actual fallback's object class

```c filename=getter.c
struct model_node { uint64 word; };
struct other_node { uint64 word; };
void wrong(struct other_node* p) {}
```

```click
verifying "getter.c";
spec enum MaybeRef { Missing, Present(struct model_node*), }
spec enum NodeRef { At(struct model_node*), }
function selected(m: MaybeRef, fallback: struct model_node*) -> struct model_node* {
    match m { MaybeRef::Missing => fallback, MaybeRef::Present(p) => p, }
}
resource source() { field model: MaybeRef; }
resource token() { field model: NodeRef; }
void wrong(struct other_node* p) {
    owns src: source();
    produces held: token();
    ensures true;
} by {
    step_until(function.exit);
    let held = fold(token(), {
        model: NodeRef::At(selected(src.model, p as (void *) as (struct model_node *)))
    });
}
```

```expect
fail: algebraic initializer passes a pointer argument not shown to satisfy `is_a<struct model_node>`
```
