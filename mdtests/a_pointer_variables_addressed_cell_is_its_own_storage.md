# `*(&p)` for a pointer variable names the variable's own storage

`*(&e)` names the place `e`. For a bare pointer variable `p`, the place `p`
alone is refused in a resource, so `*(&p)` keeps naming the variable's own
storage: here, the local `saved`, separate from `n->next`.

```c filename=local.c
struct node { struct node *next; };
void clear_next(struct node *n) {
    struct node *saved = n->next;
    n->next = 0;
}
```

```click
verifying "local.c";
void clear_next(struct node* n) {
    owns n->next;
} by {
    step();
    have separate(memory(*(&saved)), memory(n->next)) by close();
    step_until(function.exit);
}
```

```expect
pass
```
