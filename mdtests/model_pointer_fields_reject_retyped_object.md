# A cast cannot replace a model field’s original object class

The two struct pointers share the kernel pointer carrier. Casting through
`void*` preserves the original class and cannot satisfy the other field type.

```c filename=model_fields.c
struct model_node { uint64 word; };
struct other_node { uint64 word; };
void wrong(struct other_node* p) {}
```

```click
verifying "model_fields.c";
spec enum NodeRef { At(struct model_node*), }
resource token() { field model: NodeRef; }

void wrong(struct other_node* p) {
    produces held: token();
    ensures true;
} by {
    step_until(function.exit);
    let held = fold(token(), { model: NodeRef::At(p as (void *) as (struct model_node *)) });
}
```

```expect
fail: algebraic initializer passes a pointer argument not shown to satisfy `is_a<struct model_node>`
```
