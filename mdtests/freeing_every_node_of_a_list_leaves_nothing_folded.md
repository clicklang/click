# Freeing every node of a list leaves nothing folded

`destroy` hands the rest of the list to its recursive call before it returns, so
no folded owner is left. The true control for
`freeing_only_the_head_of_a_list_leaks_the_rest.md`.

```c filename=freeing_every_node_of_a_list_leaves_nothing_folded.c
struct node { struct node* next; int32 v; };
void destroy(struct node* p) {
    if (p == 0) { return; }
    struct node* rest = p->next;
    free(p);
    destroy(rest);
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

verifying "freeing_every_node_of_a_list_leaves_nothing_folded.c";

void destroy(struct node* p) {
    decreases list(p);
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
pass
```
