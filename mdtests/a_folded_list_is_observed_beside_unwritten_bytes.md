# A folded list is observed beside unwritten bytes

Taking the `h->next != 0` branch observes the folded `list(h->next)`, whose body
reads `h->next->next`. The fold of that list read the cell, so it was written,
whatever the unrelated buffer `b` holds.

```c filename=observed.c
struct node { struct node *next; };
int g(struct node *h, unsigned char *b) { if (h->next) { return 1; } return 1; }
```

```click
resource list(p: struct node*) { if p != 0 { owns p->next; owns list(p->next); } }
verifying "observed.c";

int32 g(struct node* h, uint8* b) {
    requires h != 0;
    owns list(h);
    owns uninitialized(b[0..4]);
    ensures result == 1;
} by {
    unfold(list(h));
    if h->next == 0 { step_until(function.exit); fold(list(h)); close(); }
    else { step_until(function.exit); fold(list(h)); close(); }
}
```

```expect
pass
```
