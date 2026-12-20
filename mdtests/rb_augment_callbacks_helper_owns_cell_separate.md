# Cell-level separation is enough for the owned callback footprints

`mdtests/rb_augment_callbacks_helper_owns.md` separates the whole callback
table from the whole node in its contract. This fixture states just two
cell-level separation premises. Its proof starts from the checked ownership
partition, exposes the three table fields, and joins their spans to establish
the separation required by each callback. Explicit `preserve` steps then carry
each later callback field across the preceding calls.

The C is identical to `mdtests/rb_augment_callbacks_helper.md`.

```c filename=rb_augment_callbacks.c
struct node {
    struct node *left;
    struct node *right;
};

struct rb_augment_callbacks {
    void (*propagate)(struct node *node, struct node *stop);
    void (*copy)(struct node *old, struct node *new);
    void (*rotate)(struct node *old, struct node *new);
};

void dummy_propagate(struct node *node, struct node *stop) { }

void dummy_copy(struct node *old, struct node *new) { }

void dummy_rotate(struct node *old, struct node *new) { }

static const struct rb_augment_callbacks dummy_callbacks = {
    .propagate = dummy_propagate,
    .copy = dummy_copy,
    .rotate = dummy_rotate
};

void erase_augmented(struct node *node, struct node *parent,
                     const struct rb_augment_callbacks *augment) {
    augment->propagate(parent, 0);
    augment->copy(node, parent);
    augment->rotate(node, parent);
}

void erase_dummy(struct node *node, struct node *parent) {
    erase_augmented(node, parent, &dummy_callbacks);
}
```

```click
import click::separation;

verifying "rb_augment_callbacks.c";

contract void Propagate(struct node* node, struct node* stop) {
    requires node != 0;
    owns node->left;
    ensures node->left == old(node->left);
}

contract void Copy(struct node* old, struct node* new) {
    requires old != 0;
    requires new != 0;
    owns new->left;
    ensures new->left == old(new->left);
}

contract void Rotate(struct node* old, struct node* new) {
    requires new != 0;
    owns new->left;
    owns new->right;
    ensures new->left == old(new->left);
    ensures new->right == old(new->right);
}

resource callback_suite(augment: const struct rb_augment_callbacks*) {
    owns augment->propagate;
    owns augment->copy;
    owns augment->rotate;
    fact Propagate(augment->propagate);
    fact Copy(augment->copy);
    fact Rotate(augment->rotate);
}

void erase_augmented(struct node* node, struct node* parent,
                     const struct rb_augment_callbacks* augment) {
    views callback_suite(augment);
    requires node != 0;
    requires parent != 0;
    requires separate(memory(augment->copy), memory(parent->left));
    requires separate(memory(augment->rotate), memory(parent->left));
    owns parent->left;
    owns parent->right;
    ensures parent->left == old(parent->left);
    ensures parent->right == old(parent->right);
} by {
    have separate(callback_suite(augment), memory({parent->left, parent->right})) by { close(); }
    observe(callback_suite(augment));
    apply(separation::contains_refl(memory({parent->left, parent->right})));
    apply(separation::separate_restrict(
        callback_suite(augment),
        memory({parent->left, parent->right}),
        memory(augment->propagate),
        memory({parent->left, parent->right})
    ));
    apply(separation::separate_restrict(
        callback_suite(augment),
        memory({parent->left, parent->right}),
        memory(augment->copy),
        memory({parent->left, parent->right})
    ));
    apply(separation::separate_restrict(
        callback_suite(augment),
        memory({parent->left, parent->right}),
        memory(augment->rotate),
        memory({parent->left, parent->right})
    ));
    apply(separation::separate_star(memory(augment->propagate), memory(augment->copy), memory({parent->left, parent->right})));
    apply(separation::contains_joined_ranges(&augment->propagate, 0, 1, 2));
    apply(separation::separate_restrict(
        memory(augment->propagate) * memory(augment->copy), memory({parent->left, parent->right}),
        memory({augment->propagate, augment->copy}), memory({parent->left, parent->right})
    ));
    apply(separation::separate_star(
        memory({augment->propagate, augment->copy}),
        memory(augment->rotate),
        memory({parent->left, parent->right})
    ));
    apply(separation::contains_joined_ranges(&augment->propagate, 0, 2, 3));
    apply(separation::separate_restrict(
        memory({augment->propagate, augment->copy}) * memory(augment->rotate), memory({parent->left, parent->right}),
        memory({augment->propagate, augment->copy, augment->rotate}), memory({parent->left, parent->right})
    ));
    apply(separation::contains_subrange(&parent->left, 0, 2, 0, 1));
    apply(separation::contains_subrange(&parent->left, 0, 2, 1, 2));
    apply(separation::contains_refl(memory({augment->propagate, augment->copy, augment->rotate})));
    apply(separation::separate_restrict(
        memory({augment->propagate, augment->copy, augment->rotate}),
        memory({parent->left, parent->right}),
        memory({augment->propagate, augment->copy, augment->rotate}),
        memory(parent->left)
    ));
    apply(separation::separate_restrict(
        memory({augment->propagate, augment->copy, augment->rotate}),
        memory({parent->left, parent->right}),
        memory({augment->propagate, augment->copy, augment->rotate}),
        memory(parent->right)
    ));
    step();
    have separate(statement(0).footprint, memory(augment->copy)) by { close(); }
    have at(statement(0).exit, augment->copy) == at(statement(0).entry, augment->copy) by {
        preserve(memory(augment->copy), statement(0));
    }
    step();
    have separate(statement(0).footprint, memory(augment->rotate)) by { close(); }
    have at(statement(0).exit, augment->rotate) == at(statement(0).entry, augment->rotate) by {
        preserve(memory(augment->rotate), statement(0));
    }
    have separate(statement(1).footprint, memory(augment->rotate)) by { close(); }
    have at(statement(1).exit, augment->rotate) == at(statement(1).entry, augment->rotate) by {
        preserve(memory(augment->rotate), statement(1));
    }
    step();
}
```

```expect
pass
```
