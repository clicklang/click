# A call retains its abstract resource bound without unfolding recursive cells

```c filename=footprint.c
struct node { struct node *next; };
void touch(struct node *child) {}
void caller(struct node *child, int *slot) { touch(child); }
```

```click
import click::separation;
verifying "footprint.c";
resource list(p: struct node*) {
    if p != 0 {
        owns p->next;
        owns list(p->next);
    }
}
void touch(struct node* child) { owns list(child); }
void caller(struct node* child, int32* slot) {
    owns list(child);
    owns *slot;
} by {
    have separate(list(child), memory(*slot)) by { close(); }
    step();
    have contains(at(statement(0).entry, list(child)), statement(0).footprint) by { close(); }
    apply(separation::contains_refl(memory(*slot)));
    apply(separation::separate_restrict(at(statement(0).entry, list(child)), memory(*slot), statement(0).footprint, memory(*slot)));
    have *slot == at(statement(0).entry, *slot) by {
        close();
    }
}
```

```expect
pass
```
