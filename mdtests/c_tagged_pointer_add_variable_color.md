# Adding a variable tag to a cast pointer preserves its tagged carrier

Linux's `rb_set_parent_color` encodes a node's parent pointer and color bit with
addition (`(unsigned long)p + color`) rather than bitwise OR. When the pointer
comes from a pointer-to-integer cast, adding a non-carrier integer tag retains
the tagged pointer representation independently of facts, and a later masked
integer-to-pointer cast checks alignment and tag bounds with facts.

```c filename=tagged_add.c
struct rb_node {
    unsigned long __rb_parent_color;
};

static inline void rb_set_parent_color(struct rb_node *rb,
                                       struct rb_node *p, int color)
{
    rb->__rb_parent_color = (unsigned long)p + color;
}
```

```click
import click::integer;
verifying "tagged_add.c";

void rb_set_parent_color(struct rb_node* rb, struct rb_node* p, int32 color) {
    owns rb->__rb_parent_color;
    requires rb != 0;
    requires aligned(p, 8);
    requires 0 <= color;
    requires color <= 1;
    ensures rb->__rb_parent_color == address(p) + color;
    ensures ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p;
    ensures (rb->__rb_parent_color & 1) == color;
} by {
    have aligned(p, 4) by { deduce(aligned(p, 8)); }
    step_until(function.exit);
    if color == 0 {
        have rb->__rb_parent_color == address(p) by {
            rewrite(rb->__rb_parent_color, (address(p) + (color as uint64)) as uint64);
            rewrite(color, 0);
            close();
        }
        have rb->__rb_parent_color == address(p) + color by {
            rewrite(color, 0);
            close();
        }
        have (address(p) & 7u64) == 0u64 by close();
        apply(integer::uint64_mask_subset(address(p), 7u64, 1u64));
        have (rb->__rb_parent_color & 1) == color by {
            rewrite(rb->__rb_parent_color, address(p));
            rewrite(color, 0);
            close();
        }
        have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
        finish();
        close();
    } else {
        have color == 1 by { deduce(0 <= color, color <= 1, not(color == 0)); }
        have rb->__rb_parent_color == ((address(p) + 1u64) as uint64) by {
            rewrite(rb->__rb_parent_color, (address(p) + (color as uint64)) as uint64);
            rewrite(color, 1);
            close();
        }
        have rb->__rb_parent_color == address(p) + color by {
            rewrite(color, 1);
            close();
        }
        have (address(p) & 7u64) == 0u64 by close();
        apply(integer::uint64_mask_subset(address(p), 7u64, 1u64));
        apply(integer::uint64_or_disjoint(address(p), 1u64));
        have rb->__rb_parent_color == (address(p) | 1u64) by {
            rewrite(rb->__rb_parent_color, (address(p) + 1u64) as uint64);
            close();
        }
        have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
        apply(integer::uint64_and_or(address(p), 1u64, 1u64));
        have (rb->__rb_parent_color & 1u64) == 1u64 by {
            rewrite(rb->__rb_parent_color, address(p) | 1u64);
            rewrite((address(p) | 1u64) & 1u64, (address(p) & 1u64) | (1u64 & 1u64));
            close();
        }
        have (rb->__rb_parent_color & 1) == color by {
            rewrite(color, 1);
            close();
        }
        finish();
        close();
    }
}
```

```expect
pass
```
