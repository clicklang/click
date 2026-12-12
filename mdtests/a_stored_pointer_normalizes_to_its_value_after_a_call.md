# A stored pointer retains its value after a call

`link` stores `p` into `q->left` and then calls a function that changes only
`p->tag`. The proof preserves `q->left` across the call explicitly, from the
separation of the two owned fields. Then `close()` checks that the current link
read has the recorded value `p`. The fixture checks that the stored pointer's
value is retained once the cell is preserved across the call.

```c filename=a_stored_pointer_normalizes_to_its_value_after_a_call.c
struct node { uint64 tag; struct node *left; };
void touch(struct node *p) { p->tag = 1; }
void link(struct node *p, struct node *q) { q->left = p; touch(p); }
```

```click
verifying "a_stored_pointer_normalizes_to_its_value_after_a_call.c";
void touch(struct node *p) {
    owns p->tag;
    ensures p->tag == 1;
}
void link(struct node *p, struct node *q) {
    owns p->tag; owns q->left;
    ensures q->left == p;
} by {
    step();
    step(touch);
    have separate(memory(p->tag), memory(q->left)) by { close(); }
    have separate(statement(1).footprint, memory(q->left)) by {
        deduce(separate(memory(p->tag), memory(q->left)));
    }
    have q->left == at(statement(1).entry, q->left) by {
        preserve(memory(q->left), statement(1));
    }
    have q->left == p by { close(); }
}
```

```expect
pass
```
