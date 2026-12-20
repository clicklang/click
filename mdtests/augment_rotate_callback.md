# A rotation helper calls an augmentation callback through a named contract

An augmented tree rotation takes the augmentation update as a callback, exactly
as Linux's `__rb_erase_color` takes `augment_rotate`. The helper rewires two
links, hands the old and new subtree roots to the callback, and returns the new
root. The callback is abstract: only the named contract `AugmentRotate`
justifies the indirect call.

The `augmented` cells stay outside the `shape` resource, so the callback can own
the two cells it updates while only viewing the tree the rotation rebuilt.
`bump` and `reset` form `AugmentRotate(&bump)` and `AugmentRotate(&reset)` at
the call site with no theorem.

The rotation helper consumes one folded `shape(node)` and owns the two
`augmented` cells beside it. `node->right->augmented` loads its base through
`node->right`, a cell that `shape(node)` owns, so this contract is exactly the
case where a resource clause reads a cell another clause of the same contract
supplies from inside a folded composite.

```c filename=augment_rotate.c
struct node {
    struct node *left;
    struct node *right;
    int32 augmented;
};

struct node *rotate_left(struct node *node,
                         void (*augment_rotate)(struct node *old, struct node *new)) {
    struct node *pivot = node->right;
    struct node *middle = pivot->left;
    node->right = middle;
    pivot->left = node;
    augment_rotate(node, pivot);
    return pivot;
}

void bump(struct node *old, struct node *new) { new->augmented = old->augmented + 1; }
void reset(struct node *old, struct node *new) { old->augmented = 0; new->augmented = 0; }
void clobber(struct node *old, struct node *new) { new->augmented = 0; old->left = 0; }
void steal(struct node *old, struct node *new) { new->augmented = old->augmented; }

struct node *rotate_bump(struct node *node) {
    return rotate_left(node, &bump);
}

struct node *rotate_reset(struct node *node) {
    return rotate_left(node, &reset);
}
```

```click
resource shape(node: struct node*) {
    if node != 0 {
        owns node->left;
        owns node->right;
        owns shape(node->left);
        owns shape(node->right);
        fact defined(node->left);
        fact defined(node->right);
    }
}

resource saved_left_link(node: struct node*) {
    owns node->left;
    fact defined(node->left);
}

verifying "augment_rotate.c";

contract void AugmentRotate(struct node* old, struct node* new) {
    requires old != 0;
    requires new != 0;
    requires old != new;
    requires 0 <= old->augmented;
    requires old->augmented < 1000;
    views shape(new);
    owns old->augmented;
    owns new->augmented;
    ensures 0 <= new->augmented;
    ensures new->augmented <= 1000;
}

void bump(struct node* old, struct node* new) {
    requires old != 0;
    requires new != 0;
    requires old != new;
    requires 0 <= old->augmented;
    requires old->augmented < 1000;
    views shape(new);
    owns old->augmented;
    owns new->augmented;
    ensures 0 <= new->augmented;
    ensures new->augmented <= 1000;
}

void reset(struct node* old, struct node* new) {
    requires old != 0;
    requires new != 0;
    requires old != new;
    views shape(new);
    owns old->augmented;
    owns new->augmented;
    ensures 0 <= new->augmented;
    ensures new->augmented <= 1000;
} by {
    // The borrowed shape exposes both child links and their combined span.
    observe(shape(new));
    have separate(memory(old->augmented), shape(new)) by { close(); }
    apply(click::separation::contains_refl(memory(old->augmented)));
    apply(click::separation::separate_restrict(memory(old->augmented), shape(new), memory(old->augmented), memory(new->left)));
    apply(click::separation::separate_restrict(memory(old->augmented), shape(new), memory(old->augmented), memory(new->right)));
    apply(click::separation::separate_star(memory(new->left), memory(new->right), memory(old->augmented)));
    apply(click::separation::contains_joined_ranges(new as (struct node**), 0, 1, 2));
    have contains(memory(new->left) * memory(new->right), memory((new as (struct node**))[0..2])) by { close(); }
    apply(click::separation::separate_restrict(memory(new->left) * memory(new->right), memory(old->augmented), memory((new as (struct node**))[0..2]), memory(old->augmented)));
    apply(click::separation::separate_star(memory((new as (struct node**))[0..2]), memory(new->left), memory(old->augmented)));
    apply(click::separation::separate_star(memory((new as (struct node**))[0..2]) * memory(new->left), memory(new->right), memory(old->augmented)));
    apply(click::separation::separate_symm(memory((new as (struct node**))[0..2]) * memory(new->left) * memory(new->right), memory(old->augmented)));
    step();
    have separate(memory(new->augmented), shape(new)) by { close(); }
    apply(click::separation::contains_refl(memory(new->augmented)));
    apply(click::separation::separate_restrict(memory(new->augmented), shape(new), memory(new->augmented), memory(new->left)));
    apply(click::separation::separate_restrict(memory(new->augmented), shape(new), memory(new->augmented), memory(new->right)));
    apply(click::separation::separate_star(memory(new->left), memory(new->right), memory(new->augmented)));
    apply(click::separation::contains_joined_ranges(new as (struct node**), 0, 1, 2));
    have contains(memory(new->left) * memory(new->right), memory((new as (struct node**))[0..2])) by { close(); }
    apply(click::separation::separate_restrict(memory(new->left) * memory(new->right), memory(new->augmented), memory((new as (struct node**))[0..2]), memory(new->augmented)));
    apply(click::separation::separate_star(memory((new as (struct node**))[0..2]), memory(new->left), memory(new->augmented)));
    apply(click::separation::separate_star(memory((new as (struct node**))[0..2]) * memory(new->left), memory(new->right), memory(new->augmented)));
    apply(click::separation::separate_symm(memory((new as (struct node**))[0..2]) * memory(new->left) * memory(new->right), memory(new->augmented)));
    step();
    step();
    close();
}

struct node* rotate_left(
    struct node* node,
    void (*augment_rotate)(struct node*, struct node*)
) {
    requires AugmentRotate(augment_rotate);
    requires node != 0;
    requires node->right != 0;
    requires node != node->right;
    requires 0 <= node->augmented;
    requires node->augmented < 1000;
    consumes shape(node);
    owns node->augmented;
    owns node->right->augmented;
    produces shape(result);

    ensures result == old(node->right);
    ensures 0 <= result->augmented;
    ensures result->augmented <= 1000;
} by {
    unfold(shape(node));
    have defined(node->left) by close();
    // Carry the untouched link reads across each store before folding.
    step_until(statement(1).entry);
    have separate(memory((&pivot)[0]), memory(node->left)) by close();
    have separate(statement(0).region(0).footprint, memory(node->left)) by {
        deduce(separate(memory((&pivot)[0]), memory(node->left)));
    }
    have at(statement(0).region(0).exit, defined(node->left)) by {
        preserve(memory(node->left), statement(0).region(0));
    }
    have separate(statement(0).region(1).footprint, memory(node->left)) by {
        deduce(separate(memory((&pivot)[0]), memory(node->left)));
    }
    have defined(node->left) by {
        preserve(memory(node->left), statement(0).region(1));
    }
    have pivot == node->right by close();
    fold(saved_left_link(node));
    unfold(shape(pivot));
    unfold(saved_left_link(node));
    have defined(node->left) by close();
    step_until(statement(2).entry);
    have separate(memory((&middle)[0]), memory(node->left)) by close();
    have separate(statement(1).region(0).footprint, memory(node->left)) by {
        deduce(separate(memory((&middle)[0]), memory(node->left)));
    }
    have at(statement(1).region(0).exit, defined(node->left)) by {
        preserve(memory(node->left), statement(1).region(0));
    }
    have separate(statement(1).region(1).footprint, memory(node->left)) by {
        deduce(separate(memory((&middle)[0]), memory(node->left)));
    }
    have defined(node->left) by {
        preserve(memory(node->left), statement(1).region(1));
    }
    have separate(memory(node->left), memory(node->right)) by { close(); }
    have defined(pivot->right) by { close(); }
    have separate(memory(pivot->right), memory(node->right)) by { close(); }
    have node->augmented == old(node->augmented) by close();
    have separate(memory(node->augmented), memory(node->right)) by close();
    step_until(statement(3).entry);
    have separate(statement(2).footprint, memory(node->left)) by {
        deduce(at(statement(2).entry, separate(memory(node->left), memory(node->right))));
    }
    have defined(node->left) by { preserve(memory(node->left), statement(2)); }
    have separate(statement(2).footprint, memory(pivot->right)) by {
        deduce(at(statement(2).entry, separate(memory(pivot->right), memory(node->right))));
    }
    have defined(pivot->right) by { preserve(memory(pivot->right), statement(2)); }

    have separate(memory(node->left), memory(pivot->left)) by { close(); }
    have defined(node->right) by { close(); }
    have node->right == middle by { close(); }
    have separate(memory(node->right), memory(pivot->left)) by { close(); }
    have defined(pivot->right) by { close(); }
    have separate(memory(pivot->right), memory(pivot->left)) by { close(); }
    have separate(statement(2).footprint, memory(node->augmented)) by {
        deduce(at(statement(2).entry, separate(memory(node->augmented), memory(node->right))));
    }
    have node->augmented == at(statement(2).entry, node->augmented) by {
        close();
    }
    have node->augmented == old(node->augmented) by {
        rewrite(node->augmented, at(statement(2).entry, node->augmented));
        close();
    }
    have separate(memory(node->augmented), memory(pivot->left)) by close();
    step_until(statement(4).entry);
    have separate(statement(3).footprint, memory(node->left)) by {
        deduce(at(statement(3).entry, separate(memory(node->left), memory(pivot->left))));
    }
    have defined(node->left) by { preserve(memory(node->left), statement(3)); }
    have separate(statement(3).footprint, memory(node->right)) by {
        deduce(at(statement(3).entry, separate(memory(node->right), memory(pivot->left))));
    }
    have defined(node->right) by { preserve(memory(node->right), statement(3)); }
    have node->right == at(statement(3).entry, node->right) by { preserve(memory(node->right), statement(3)); }
    have node->right == middle by {
        rewrite(node->right, at(statement(3).entry, node->right));
        close();
    }
    have pivot->left == node by { close(); }
    have separate(statement(3).footprint, memory(pivot->right)) by {
        deduce(at(statement(3).entry, separate(memory(pivot->right), memory(pivot->left))));
    }
    have defined(pivot->right) by { preserve(memory(pivot->right), statement(3)); }
    have defined(pivot->left) by { close(); }
    have separate(statement(3).footprint, memory(node->augmented)) by {
        deduce(at(statement(3).entry, separate(memory(node->augmented), memory(pivot->left))));
    }
    have node->augmented == at(statement(3).entry, node->augmented) by {
        close();
    }
    have node->augmented == old(node->augmented) by {
        rewrite(node->augmented, at(statement(3).entry, node->augmented));
        close();
    }
    fold(shape(node));
    fold(shape(pivot));
    have 0 <= node->augmented by {
        rewrite(node->augmented, old(node->augmented));
        close();
    }
    have node->augmented < 1000 by {
        rewrite(node->augmented, old(node->augmented));
        close();
    }
    // The pivot's address class holds read-over-write pointer equalities
    // whose offsets are not affine, so the ownership boundary of the
    // callback's view is stated explicitly: its two links against the frame.
    have separate(
        memory((pivot as (struct node**))[0..2]),
        memory(node->augmented) * memory(pivot->augmented)
            * memory((&pivot as (uint8*))[0..8]) * memory((&middle as (uint8*))[0..8])
    ) by close();
    step();
    step();
    close();
}

struct node* rotate_bump(struct node* node) {
    requires node != 0;
    requires node->right != 0;
    requires node != node->right;
    requires 0 <= node->augmented;
    requires node->augmented < 1000;
    consumes shape(node);
    owns node->augmented;
    owns node->right->augmented;
    produces shape(result);

    ensures result == old(node->right);
    ensures 0 <= result->augmented;
    ensures result->augmented <= 1000;
}

struct node* rotate_reset(struct node* node) {
    requires node != 0;
    requires node->right != 0;
    requires node != node->right;
    requires 0 <= node->augmented;
    requires node->augmented < 1000;
    consumes shape(node);
    owns node->augmented;
    owns node->right->augmented;
    produces shape(result);

    ensures result == old(node->right);
    ensures 0 <= result->augmented;
    ensures result->augmented <= 1000;
}
```

```expect
pass
```
