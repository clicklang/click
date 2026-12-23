# A call that consumes a recursive resource bounds its footprint by it

A resource-derived call writes only memory the caller hands it. When it consumes a recursive resource and produces another, the call still publishes `contains(input, footprint)`, so a cell the caller kept is carried across the call through `separation::separate_restrict` and `close()`.

```c filename=consuming.c
struct node { struct node *next; };
void touch(struct node *child) {}
void caller(struct node *child, int *slot) { touch(child); }
```

```click
import click::separation;
verifying "consuming.c";
resource list(p: struct node*) { if p != 0 { owns p->next; owns list(p->next); } }
resource relist(p: struct node*) { owns list(p); }
void touch(struct node* child) { consumes list(child); produces relist(child); } by { fold(relist(child)); }
void caller(struct node* child, int32* slot) { consumes list(child); owns *slot; produces relist(child); } by {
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
