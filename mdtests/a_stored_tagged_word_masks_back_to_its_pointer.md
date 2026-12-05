# A stored tagged word masks back to its pointer

An inline helper stores a pointer with a zero color tag in a word, the way
`rb_set_parent_color` does. The word's representation carrier is the pointer,
so the stored word, reloaded, masked and cast back, is that pointer: the
cast's equality and the read through it follow from the store itself, not
from a numeric fact chosen while the cast was lowered.

```c filename=tagged_parent.c
struct node { unsigned long word; int size; };

static inline void set_parent_color(struct node *n, struct node *p, int color) {
    n->word = (unsigned long)p | color;
}

int reparent(struct node *n, struct node *p) {
    set_parent_color(n, p, 0);
    return ((struct node *)(n->word & ~3UL))->size;
}
```

```click
verifying "tagged_parent.c";
int32 reparent(struct node* n, struct node* p) {
    requires p != 0;
    requires aligned(p, 8);
    requires separate(memory(n->word), memory(p->size));
    owns n->word;
    owns p->size;
    ensures n->word == address(p);
    ensures ((n->word & ~3) as (struct node *)) == p;
    ensures result == p->size;
} by {
    step();
    have n->word == address(p) by close();
    have ((n->word & ~3) as (struct node *)) == p by close();
    step();
    close();
}
```

```expect
pass
```
