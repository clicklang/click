# An incremented stored word keeps its cast pointer through an explicit chain

Adding 1 to a stored word whose low bit is clear leaves the word under `~3`
unchanged, so its pointer cast is unchanged too. `uint64_or_disjoint` turns
the addition into an OR of disjoint bits, the mask removes the OR, and the
stored word's equation carries the numeric fact across the store, where the
cast closes from it.

```c filename=tag.c
struct node { unsigned long w; };
void blacken(struct node *n) { n->w = n->w + 1; }
```

```click
import click::integer;
verifying "tag.c";
void blacken(struct node* n) {
    owns n->w;
    requires (n->w & 1) == 0;
    ensures ((n->w & ~3) as (struct node *)) == old((n->w & ~3) as (struct node *));
} by {
    apply(integer::uint64_or_disjoint(n->w, 1u64));
    have ((n->w | 1u64) & ~3) == (n->w & ~3) by close();
    have (((n->w + 1u64) as uint64) & ~3) == (n->w & ~3) by {
        rewrite(((n->w + 1u64) as uint64), n->w | 1u64);
        close();
    }
    step();
    have n->w == ((old(n->w) + 1u64) as uint64) by close();
    have (n->w & ~3) == (old(n->w) & ~3) by {
        rewrite(n->w, ((old(n->w) + 1u64) as uint64));
        close();
    }
    have ((n->w & ~3) as (struct node *)) == old((n->w & ~3) as (struct node *)) by close();
    step_until(function.exit);
}
```

```expect
pass
```
