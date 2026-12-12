verifying "inputs/lib/rbtree.c";
import "rbtree_base.click";
import click::integer;

resource linked_parent(node: struct rb_node*, parent: struct rb_node*) {
    owns node->__rb_parent_color;
    fact node->__rb_parent_color == address(parent);
}

// The slot may be the root or either child. The caller owns the context
// around it and supplies a fresh node with no initialized links required.
void rb_link_node(struct rb_node* node, struct rb_node* parent, struct rb_node** rb_link) {
    requires node != 0;
    requires aligned(node, 8);
    requires aligned(parent, 8);
    consumes uninitialized(node->__rb_parent_color);
    consumes uninitialized(node->rb_left);
    consumes uninitialized(node->rb_right);
    owns rb_link[0..1];
    requires rb_link[0] == 0;
    produces leaf: rb_at(node);
    ensures rb_link[0] == node;
    ensures leaf.model == RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty);
} by {
    step();
    have node->__rb_parent_color == address(parent);
    fold(linked_parent(node, parent));
    step_until(statement(2).entry);
    have node->rb_left == 0;
    have node->rb_right == 0;
    step();
    have separate(memory(rb_link[0]), memory(node->rb_left)) by { close(); }
    have separate(statement(2).footprint, memory(node->rb_left)) by {
        deduce(separate(memory(rb_link[0]), memory(node->rb_left)));
    }
    have node->rb_left == at(statement(2).entry, node->rb_left) by {
        preserve(memory(node->rb_left), statement(2));
    }
    have separate(memory(rb_link[0]), memory(node->rb_right)) by { close(); }
    have separate(statement(2).footprint, memory(node->rb_right)) by {
        deduce(separate(memory(rb_link[0]), memory(node->rb_right)));
    }
    have node->rb_right == at(statement(2).entry, node->rb_right) by {
        preserve(memory(node->rb_right), statement(2));
    }
    step();
    unfold(linked_parent(node, parent));
    have (address(parent) & 7u64) == 0u64 by close();
    apply(integer::uint64_mask_subset(address(parent), 7u64, 1u64));
    apply(integer::uint64_mask_subset(address(parent), 7u64, 3u64));
    have node->__rb_parent_color == address(parent);
    have aligned(parent, 4) by deduce(aligned(parent, 8));
    have (node->__rb_parent_color & 1) == 0;
    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == parent;
    reveal(color_bit(Color::Red));
    reveal(rb_parent_is(RbTree::Empty, node));
    let l = fold(rb_at(node->rb_left), { model: RbTree::Empty });
    let r = fold(rb_at(node->rb_right), { model: RbTree::Empty });
    let leaf = fold(rb_at(node), { model: RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty), left: l, right: r });
    close();
}
