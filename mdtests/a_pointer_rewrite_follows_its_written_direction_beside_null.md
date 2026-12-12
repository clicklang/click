# A pointer rewrite follows its written direction beside null

An address comparison with null states null on the right, whichever order
it was written in. A `rewrite` equality takes its direction from the order
the tactic wrote: `rewrite(parent, n->next)` replaces `parent`, which holds
null, and `rewrite(n->next, parent)` replaces `n->next`. Both orders state
the same comparison, `n->next == 0`, so the direction comes from the tactic,
not from the comparison's operand order.

```c filename=a_pointer_rewrite_follows_its_written_direction_beside_null.c
struct node { struct node *next; };

void clear(struct node *n) {
    struct node *parent = 0;
    n->next = parent;
}
```

```click
import click::separation;
verifying "a_pointer_rewrite_follows_its_written_direction_beside_null.c";

void clear(struct node *n) {
    owns n->next;
} by {
    step(); step(); step();
    have n->next == parent by close();
    have parent == 0 or n != parent by {
        rewrite(parent, n->next);
        close();
    }
    have n->next == 0 by {
        rewrite(n->next, parent);
        close();
    }
    step_until(function.exit);
}
```

```expect
pass
```
