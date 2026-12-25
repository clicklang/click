# A list is not folded over a link nobody wrote

A fold reads `n->next` to name the rest of the list, so it must show that the link
was written. Only a list already held may take that as established.

```c filename=link.c
struct node { int v; struct node *next; };
void f(struct node *n, unsigned char *p) {
    n->v = 0;
}
```

```click
resource list(p: struct node*) {
    if p != 0 {
        owns *p;
        owns list(p->next);
    }
}

verifying "link.c";

void f(struct node* n, uint8* p) {
    requires n != 0;
    consumes uninitialized(*n);
    owns uninitialized(p[0..4]);
    produces list(n);
} by {
    step_until(function.exit);
    fold(list(n));
    close();
}
```

```expect
fail: has not initialized every byte of it
```
