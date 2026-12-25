# A body names a child through the field beside its unwritten one

`v` may be unwritten and `next` is written, so the body may read `p->next` to name
the rest of the list, whichever of the two fields it lists first.

```c filename=t.c
struct node { int v; struct node *next; };
void f(struct node *n) { n->next = 0; }
```

```click
resource list(p: struct node*) {
    if p != 0 {
        owns uninitialized(p->v);
        owns p->next;
        owns list(p->next);
    }
}
verifying "t.c";
void f(struct node* n) {
    requires n != 0;
    consumes uninitialized(*n);
    produces list(n);
} by {
    step();
    fold(list(n->next));
    fold(list(n));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
