# A rewrite passes over a disjunct that folded to true

A C local assigned the null pointer holds the constant null, so the
disjunct `parent == 0` of `parent == 0 or n != parent` is the closed truth
value `true`. A pointer `rewrite` of `parent` finds nothing in that disjunct
and rewrites the other one. Before, the closed disjunct refused the whole
rewrite with "`rewrite` pointer equality expects a condition goal".

```c filename=a_rewrite_passes_over_a_disjunct_that_folded_to_true.c
struct node { struct node *next; };

void clear(struct node *n) {
    struct node *parent = 0;
    n->next = parent;
}
```

```click
import click::separation;
verifying "a_rewrite_passes_over_a_disjunct_that_folded_to_true.c";

void clear(struct node *n) {
    owns n->next;
} by {
    step(); step(); step();
    have n->next == parent by close();
    have parent == 0 or n != parent by {
        rewrite(parent, n->next);
        close();
    }
    step_until(function.exit);
}
```

```expect
pass
```
