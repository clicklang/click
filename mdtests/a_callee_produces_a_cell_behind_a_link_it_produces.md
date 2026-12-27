# a callee produces a cell behind a link it also produces

The callee's proof showed the clauses it produces, so the caller takes `root->next->p`
without showing again that `p` lies in the object `root->next` designates.

```c filename=run.c
struct slot { struct slot *next; int32 *p; };
void chained(struct slot *root) {}
void user(struct slot *root) {}
void reversed(struct slot *root) {}
void expose_c(struct slot *root) {}
void call_c(struct slot *root) { expose_c(root); }
```

```click
verifying "run.c";
spec enum Shape { A, B }
resource leaf(p: int32*) { field tag: int32; owns *p; }
resource bundle(root: struct slot*) {
    field shape: Shape;
    field tag: int32;
    match shape {
        Shape::A => { owns root->p; owns child: leaf(root->p); fact child.tag == tag; },
        Shape::B => { owns root->p; owns child: leaf(root->p); fact child.tag == tag; },
    }
}
resource chain_bundle(root: struct slot*) {
    field shape: Shape;
    field tag: int32;
    match shape {
        Shape::A => {
            owns root->next;
            owns root->next->p;
            owns child: leaf(root->next->p);
            fact child.tag == tag;
        },
        Shape::B => {
            owns root->next;
            owns root->next->p;
            owns child: leaf(root->next->p);
            fact child.tag == tag;
        },
    }
}
void expose_c(struct slot* root) {
    consumes state: chain_bundle(root);
    produces out: leaf(root->next->p);
    produces root->next->p;
    produces root->next;
    ensures defined(root->next);
    ensures defined(root->next->p);
} by {
    match state.shape {
        Shape::A => { let { child: out } = unfold(state); step_until(function.exit); },
        Shape::B => { let { child: out } = unfold(state); step_until(function.exit); },
    }
}
void call_c(struct slot* root) {
    consumes state: chain_bundle(root);
    produces out: leaf(root->next->p);
    produces root->next->p;
    produces root->next;
} by {
    let { out: out } = step(expose_c, { state: state });
}
```

```expect
pass
```
