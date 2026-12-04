# A checked model helper cannot receive an incompatible object pointer

```c filename=helper.c
struct model_node { uint64 word; };
struct other_node { uint64 word; };
void wrong(struct other_node* p) {}
```

```click
verifying "helper.c";
spec enum NodeRef { At(struct model_node*), }
function wrapped(p: struct model_node*) -> NodeRef { NodeRef::At(p) }
resource token() { field model: NodeRef; }
void wrong(struct other_node* p) {
    produces held: token();
    ensures true;
} by {
    step_until(function.exit);
    let held = fold(token(), { model: wrapped(p as (void *) as (struct model_node *)) });
}
```

```expect
fail: algebraic initializer passes a pointer argument not shown to satisfy `is_a<struct model_node>`
```
