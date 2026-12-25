# Freeing only the head of a list leaks the rest

`destroy` is given the whole list and frees one node. The rest, `list(p->next)`,
is still folded at the exit and may own the other nodes.

```c filename=freeing_only_the_head_of_a_list_leaks_the_rest.c
struct node { struct node* next; int32 v; };
void destroy(struct node* p) {
    if (p == 0) { return; }
    free(p);
}
```

```click
resource list(p: struct node*) {
    if p != 0 {
        owns *p;
        owns allocation(p, 16);
        owns list(p->next);
    }
}

verifying "freeing_only_the_head_of_a_list_leaks_the_rest.c";

void destroy(struct node* p) {
    consumes list(p);
} by {
    if p == 0 {
        step_until(function.exit);
        close();
    } else {
        unfold(list(p));
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: may still own a live allocation
```
