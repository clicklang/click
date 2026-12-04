# Folding infers the witness from the stored word

After storing a tail's address into the word, folding the resource binds the
witness to that tail without an explicit witness argument to `fold`: the proof
names the word's stored origin and shows its low bit is zero from alignment.
The `where` fact then binds the inferred witness when the resource folds.

```c filename=resource_witness_fold_infers_origin.c
struct node {
    int32 value;
    unsigned long word;
};

void link(struct node* node, struct node* tail) {
    node->word = (unsigned long)tail;
}
```

```click
resource packed(node: struct node*) {
    owns *node;
    let next: struct node* where aligned(next, 8) and node->word == address(next) + (node->word & 1);
}

verifying "resource_witness_fold_infers_origin.c";

void link(struct node* node, struct node* tail) {
    requires node != 0;
    requires aligned(tail, 8);
    consumes *node;
    produces packed(node);
} by {
    step();
    have node->word == address(tail);
    have (node->word & 1) == 0 by {
        rewrite(node->word, address(tail));
        deduce(aligned(tail, 8));
    }
    have node->word == address(tail) + (node->word & 1) by {
        rewrite((node->word & 1), 0);
        rewrite(node->word, address(tail));
        close();
    }
    fold(packed(node));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
