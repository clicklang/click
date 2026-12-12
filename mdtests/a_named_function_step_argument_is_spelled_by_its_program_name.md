# A named-function step's argument is spelled by its program name

`let { l: l } = step(attach)` takes the call's arguments from the frontier, so
the instance `l` it produces is `link` of the values that call took. The first
is the pointer `pick` returned, which only the C local `target` holds.

The parser used to bind each of the callee's parameters under a hidden name,
`l.child` and `l.parent`, and the step bound those names to the call's
arguments. The raiser picked the smallest name that held a value, so it
spelled the fact `unfold(l)` adds as `q->link == l.child`. No such name exists
in the source, so an expansion that cited the fact could not be read back.
The step now binds no names for its arguments: the held instance records
them, and the raiser spells the value by the C local that holds it,
`q->link == target`.

`src/surface/tests/contract_tests.rs` checks the raised spelling.

```c filename=attach.c
struct node { struct node *link; };

void attach(struct node *child, struct node *parent) {
    parent->link = child;
}

struct node *pick(struct node *r) {
    return r;
}

void caller(struct node *r, struct node *q) {
    struct node *target = pick(r);
    attach(target, q);
}
```

```click
resource link(child: struct node*, parent: struct node*) {
    field v: int32;
    owns parent->link;
    fact parent->link == child;
}

verifying "attach.c";

void attach(struct node *child, struct node *parent) {
    consumes parent->link;
    produces l: link(child, parent);
} by {
    step_until(function.exit);
    let l = fold(link(child, parent), { v: 0 });
    close();
}

struct node *pick(struct node *r) {
    ensures 1 == 1;
}

void caller(struct node *r, struct node *q) {
    consumes q->link;
} by {
    step_until(call(attach, 0).entry);
    let { l: l } = step(attach);
    unfold(l);
    have q->link == target;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
