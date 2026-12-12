# Smart step carries prior call facts through a later opaque call

A smart modular `step()` names statement-entry facts in its simple
certificate, so the facts produced by one opaque call stay available after a
later call. The later call's footprint is `*right`, which the caller keeps
separate from `left->value`. The proof preserves that cell across the call
explicitly: it restricts the separation to the call's published footprint
and applies `preserve(...)`. The first call's ensures then carries the
unchanged cell to the postcondition.

```c filename=initialize_box.c
struct box {
    int32 value;
};

int32 initialize_box(struct box* owner, int32 value) {
    owner->value = value;
    return value;
}
```

```c filename=initialize_two_boxes.c
struct box {
    int32 value;
};

int32 initialize_two_boxes(struct box* left, struct box* right, int32 value) {
    int32 ignored;
    ignored = initialize_box(left, value);
    ignored = initialize_box(right, value);
    return left->value;
}
```

```click
resource box(owner: struct box*) {
    owns owner->value;
}

import click::separation;
verifying "initialize_box.c";
verifying "initialize_two_boxes.c";

int32 initialize_box(struct box* owner, int32 value) {
    consumes *owner;
    produces box(owner);
    ensures result == value;
    ensures owner->value == value;
}

int32 initialize_two_boxes(struct box* left, struct box* right, int32 value) {
    requires separate(memory(*left), memory(*right));
    consumes *left;
    consumes *right;
    produces box(left);
    produces box(right);
    ensures left->value == value;
    ensures right->value == value;
    ensures result == value;
} by {
    step_until(region(2).entry);
    step();
    step();
    have separate(memory(*right), memory(left->value)) by { close(); }
    have contains(memory(*right), statement(2).call(initialize_box, 0).footprint) by { close(); }
    apply(separation::contains_refl(memory(left->value)));
    apply(separation::separate_restrict(memory(*right), memory(left->value), statement(2).call(initialize_box, 0).footprint, memory(left->value)));
    have left->value == at(statement(2).call(initialize_box, 0).entry, left->value) by {
        preserve(memory(left->value), statement(2).call(initialize_box, 0));
    }
}
```

```expect
pass
```
