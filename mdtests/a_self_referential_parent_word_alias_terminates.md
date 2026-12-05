# a word whose fact names the word itself does not loop the address-word closer

A tagged parent word's fact, `n->word == address(parent) + (n->word & 1)`,
mentions the word on both sides. When the closer expands the word through
that fact and masks the result, it gets `n->word & 1` back. It keeps that
term as an atom rather than expanding it again, so it proves the goal about
the low bit instead of stopping at its work or depth bound.

```c filename=word.c
struct node { unsigned long word; };

void set_parent(struct node *n, struct node *parent, struct node *other) {
    n->word = (n->word & 1) | (unsigned long)other;
}
```

```click
verifying "word.c";

void set_parent(struct node* n, struct node* parent, struct node* other) {
    requires n != 0;
    requires aligned(parent, 8);
    requires aligned(other, 8);
    requires other != parent;
    owns n->word;
    requires n->word == address(parent) + (n->word & 1);
    ensures (n->word & 1) == (old(n->word) & 1);
}
```

```expect
pass
```
