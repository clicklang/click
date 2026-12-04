# `deduce` does not close a rewritten read from an unlisted fact

This is
[`deduce_reads_a_store_through_a_cited_equal_pointer.md`](deduce_reads_a_store_through_a_cited_equal_pointer.md)
with the goal stated through `w`, which the contract requires to equal `v`.
`deduce(parent == id)` rewrites `parent` to `id`, so the read names the store
of `v`, but `v == w` is not a listed premise. `deduce` closes from its listed
premises only, so it refuses. Listing `v == w` as well proves the goal.

```c filename=store_alias_unlisted.c
struct node { unsigned long pc; };
void put(struct node *parent, struct node *id, unsigned long v, unsigned long w) {
    id->pc = v;
}
```

```click
verifying "store_alias_unlisted.c";
void put(struct node *parent, struct node *id, uint64 v, uint64 w) {
    owns id->pc;
    requires parent == id;
    requires v == w;
    ensures 1 == 1;
} by {
    step();
    have parent->pc == w by deduce(parent == id);
    step_until(function.exit);
    close();
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
