// The insertion middle child keeps its caches and children when reparented.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_reparent.click";

void insert::rb_set_parent_color(struct rb_node* rb, struct rb_node* p, int32 color) {
    consumes tree: sized_at(rb);
    produces after: sized_at(rb);
    requires rb != 0;
    requires aligned(p, 8);
    requires color == 1;
    ensures after.model == sized_recolor(sized_reparent(old(tree.model), p), Color::Black);
} by {
    match tree.model {
        SizedTree::Empty => {
            unfold(tree);
            close();
        },
        SizedTree::Node(identity, before, shade, value, left_model, right_model) => {
            let { metadata: metadata, left: left, right: right } = unfold(tree);
            have 0 <= color by { rewrite(color, 1); close(); }
            have color <= 1 by { rewrite(color, 1); close(); }
            step();
            // The read names its version; the store gives its value.
            have rb->__rb_parent_color == (address(p) | (color as uint64)) by close();
            have rb->__rb_parent_color == address(p) + 1 by {
                rewrite(rb->__rb_parent_color, address(p) | (color as uint64));
                rewrite(color, 1);
                have (address(p) & 1u64) == 0u64 by { deduce(aligned(p, 8)); }
                apply(click::integer::uint64_or_disjoint(address(p), 1u64));
            }
            have (address(p) & 7u64) == 0u64 by close();
            apply(click::integer::uint64_mask_subset(address(p), 7u64, 3u64));
            apply(click::integer::uint64_mask_subset(address(p), 7u64, 1u64));
            apply(click::integer::uint64_mask_add_clear(address(p), 1u64, 18446744073709551612u64));
            have (rb->__rb_parent_color & ~3) == address(p) by {
                rewrite(rb->__rb_parent_color, address(p) + 1);
                close();
            }
            have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by {
                close();
            }
            apply(click::integer::uint64_mask_add_low(address(p), 1u64, 1u64));
            have (rb->__rb_parent_color & 1) == 1 by {
                rewrite(rb->__rb_parent_color, address(p) + 1);
                close();
            }
            have rb->__rb_parent_color == address(p) + (rb->__rb_parent_color & 1) by {
                rewrite((rb->__rb_parent_color & 1), 1);
                close();
            }
            reveal(color_bit(Color::Black));
            let after = fold(sized_at(rb), {
                model: SizedTree::Node(identity, p, Color::Black, value, left_model, right_model),
                metadata: metadata, left: left, right: right
            });
            reveal(sized_reparent(SizedTree::Node(identity, before, shade, value, left_model, right_model), p));
            reveal(sized_recolor(SizedTree::Node(identity, p, shade, value, left_model, right_model), Color::Black));
            step_until(function.exit);
        },
    }
}
