# A match binder's pointer is not spelled by a same-address C local

`rb_at`'s arm names a node's parent `parent`, as in
[`rb_next.md`](rb_next.md), and the C body keeps `rb_next`'s local
`struct rb_node *parent`, assigned by the unchanged `rb_parent` macro. The
proof matches the model with its own binder, `entry_parent`. It then recovers
the parent's masked address, so the assignment's read lands in the binder's
block.

After the assignment, the local and the binder share an address but not a
pointer. The local holds the read: its provenance is the load of
`node->__rb_parent_color`, and its class is the tag-only `struct rb_node`. The
binder is its own provenance and carries the full class. `parent ==
entry_parent` is therefore a provenance equality, not a tautology.

A fact about the binder raises with the binder's name. That name lowers back
to the binder's whole pointer: address, provenance, array and class. Spelling
it `parent` would lower to the local's pointer instead. The equality would
then raise to `parent == parent`, and
`link_parent_is(Link::Node(entry_identity, entry_parent), entry_parent) == 1`
would raise to a statement about the read rather than the binder.
`src/surface/proof/raise_lower_audit.rs` asserts that each of these facts
round-trips.

The reverse holds too. At the exit, the postcondition is about the returned
read, which sits at the binder's address with the read's provenance. No C
local holds that read any more. The binder's name would lower to the binder's
own pointer, so that fact stays unraised, with the reason recorded, rather
than spelled `entry_parent`.

```c filename=rbtree.h
#ifndef RBTREE_H
#define RBTREE_H
#define NULL 0

struct rb_node {
    unsigned long __rb_parent_color;
    struct rb_node *rb_right;
    struct rb_node *rb_left;
} __attribute__((aligned(sizeof(long))));

#define rb_parent(r)   ((struct rb_node *)((r)->__rb_parent_color & ~3))
#endif
```

```c filename=rb_parent_of.c
#include "rbtree.h"

struct rb_node *rb_parent_of(struct rb_node *node)
{
	struct rb_node *parent;

	parent = rb_parent(node);
	return parent;
}
```

```click
verifying "rb_parent_of.c";

spec enum Link { Node(struct rb_node*, struct rb_node*) }

function link_parent_is(link: Link, p: struct rb_node*) -> int32 {
    match link {
        Link::Node(identity, parent) => if parent == p { 1 } else { 0 },
    }
}

resource rb_at(p: struct rb_node*) {
    field model: Link;
    match model {
        Link::Node(identity, parent) => {
            owns p->__rb_parent_color;
            fact p == identity;
            fact aligned(parent, 8);
            fact p->__rb_parent_color == address(parent) + (p->__rb_parent_color & 1);
            fact ((p->__rb_parent_color & ~3) as (struct rb_node *)) == parent;
        },
    }
}

struct rb_node* rb_parent_of(struct rb_node* node) {
    owns t: rb_at(node);
    ensures link_parent_is(t.model, result) == 1;
} by {
    match t.model {
        Link::Node(entry_identity, entry_parent) => {
            unfold(t);
            have address(entry_parent) == (node->__rb_parent_color & ~3) by deduce(
                aligned(entry_parent, 8),
                node->__rb_parent_color == address(entry_parent) + (node->__rb_parent_color & 1)
            );
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == entry_parent by close();
            step();
            step();
            have parent == entry_parent by close();
            have link_parent_is(Link::Node(entry_identity, entry_parent), entry_parent) == 1 by {
                reveal(link_parent_is(Link::Node(entry_identity, entry_parent), entry_parent));
                close();
            }
            step_until(function.exit);
            let t = fold(rb_at(node), { model: Link::Node(entry_identity, entry_parent) });
            close();
        },
    }
}
```

```expect
pass
```
