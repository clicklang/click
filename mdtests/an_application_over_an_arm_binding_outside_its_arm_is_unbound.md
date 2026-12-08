# An application over an arm binding outside its arm is unbound

Unfolding `drop(t)` states that it equals a `match` whose `Node` arm applies
`reparent(rest, parent)` to the arm's bindings. The implicit closer's search
may try to unfold that application as a term of the state, where `parent`, a
`struct node*` passed for an array-reference parameter, names nothing in
scope. Elaboration reads it as unbound, the error evaluation gives its
pointer, rather than leaving the argument untyped. The search moves on and
the goal still closes. The original is `rb_remove_min` unfolded in
`examples/rbtree/rbtree-model/rbtree_model.click`.

```c filename=an_application_over_an_arm_binding_outside_its_arm_is_unbound.c
struct node { int v; };

int noop(void) {
    return 0;
}
```

```click
verifying "an_application_over_an_arm_binding_outside_its_arm_is_unbound.c";

spec enum T { Empty, Node(struct node*, struct node*, T) }

function reparent(t: T, p: struct node*) -> T {
    match t {
        T::Empty => T::Empty,
        T::Node(n, q, rest) => T::Node(n, p, rest),
    }
}

function drop(t: T) -> T {
    match t {
        T::Empty => T::Empty,
        T::Node(n, parent, rest) => reparent(rest, parent),
    }
}

theorem drop_single(t: T, a: struct node*, b: struct node*) {
    requires t == T::Node(a, b, T::Empty);
    ensures drop(t) == T::Empty by {
        reveal(drop(t)); rewrite(drop(t), match t { T::Empty() => T::Empty(), T::Node(n, parent, rest) => reparent(rest, parent) });
        close();
    }
}
```

```expect
pass
```
