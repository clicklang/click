verifying "inputs/lib/rbtree.c";
import "rbtree_insert.click";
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

// The caller keeps everything except the one pointer written by rb_link_node.
function insert_side(ctx: Context) -> int32 {
    match ctx {
        Context::Top => 0,
        Context::Left(p, gp, color, sibling, up) => 1,
        Context::Right(p, gp, color, sibling, up) => 2,
    }
}

resource insert_frame(root: struct rb_root*, parent: struct rb_node*) {
    field model: Context;
    match model {
        Context::Top => {
            fact root != 0;
            fact ctx_node_is(model, parent) == 1;
        },
        Context::Left(identity, grandparent, color, sibling_model, up_model) => {
            owns identity->__rb_parent_color;
            owns identity->rb_right;
            owns sibling: rb_at(identity->rb_right);
            fact ctx_node_is(model, parent) == 1;
            owns up: ctx_at(identity, root);
            fact identity != 0;
            fact aligned(identity, 8);
            fact aligned(grandparent, 8);
            fact identity->__rb_parent_color
                == address(grandparent) + (identity->__rb_parent_color & 1);
            fact ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent;
            fact (identity->__rb_parent_color & 1) == color_bit(color);
            fact sibling.model == sibling_model;
            fact up.model == up_model;
            fact rb_parent_is(sibling_model, identity) == 1;
            fact ctx_node_is(up_model, grandparent) == 1;
            fact up_model == ctx_reroot(up_model, grandparent);
        },
        Context::Right(identity, grandparent, color, sibling_model, up_model) => {
            owns identity->__rb_parent_color;
            owns identity->rb_left;
            owns sibling: rb_at(identity->rb_left);
            fact ctx_node_is(model, parent) == 1;
            owns up: ctx_at(identity, root);
            fact identity != 0;
            fact aligned(identity, 8);
            fact aligned(grandparent, 8);
            fact identity->__rb_parent_color
                == address(grandparent) + (identity->__rb_parent_color & 1);
            fact ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent;
            fact (identity->__rb_parent_color & 1) == color_bit(color);
            fact sibling.model == sibling_model;
            fact up.model == up_model;
            fact rb_parent_is(sibling_model, identity) == 1;
            fact ctx_node_is(up_model, grandparent) == 1;
            fact up_model == ctx_reroot(up_model, grandparent);
        },
    }
}

tactic open_insert_slot(root: struct rb_root*, parent: struct rb_node*, slot: struct rb_node**) {
    consumes c: ctx_at(0, root);
    requires ctx_node_is(c.model, parent) == 1;
    requires insert_side(c.model) == 0 implies slot == &root->rb_node;
    requires insert_side(c.model) == 1 implies slot == &parent->rb_left;
    requires insert_side(c.model) == 2 implies slot == &parent->rb_right;
    produces slot[0..1];
    produces frame: insert_frame(root, parent);
    ensures slot[0] == 0;
    ensures aligned(parent, 8);
    ensures frame.model == old(c.model);
} by {
    match c.model {
        Context::Top => {
            reveal(insert_side(Context::Top));
            have insert_side(c.model) == 0;
            have slot == &root->rb_node;
            apply(ctx_node_is_top_null(parent));
            unfold(c);
            have aligned(parent, 8) by { rewrite(parent, 0); close(); }
            have slot[0] == 0;
            let frame = fold(insert_frame(root, parent), { model: Context::Top });
        },
        Context::Left(p, gp, color, sibling, up) => {
            reveal(insert_side(Context::Left(p, gp, color, sibling, up)));
            have insert_side(c.model) == 1;
            reveal(ctx_node_is(Context::Left(p, gp, color, sibling, up), parent));
            have parent == p;
            have slot == &parent->rb_left;
            have slot == &p->rb_left;
            let { sibling: sib, up: above } = unfold(c);
            have aligned(parent, 8) by { rewrite(parent, p); close(); }
            have slot[0] == 0;
            let frame = fold(insert_frame(root, parent), { model: Context::Left(p, gp, color, sibling, up), sibling: sib, up: above });
        },
        Context::Right(p, gp, color, sibling, up) => {
            reveal(insert_side(Context::Right(p, gp, color, sibling, up)));
            have insert_side(c.model) == 2;
            reveal(ctx_node_is(Context::Right(p, gp, color, sibling, up), parent));
            have parent == p;
            have slot == &parent->rb_right;
            have slot == &p->rb_right;
            let { sibling: sib, up: above } = unfold(c);
            have aligned(parent, 8) by { rewrite(parent, p); close(); }
            have slot[0] == 0;
            let frame = fold(insert_frame(root, parent), { model: Context::Right(p, gp, color, sibling, up), sibling: sib, up: above });
        },
    }
}

// Rejoin the exact slot and leaf returned by rb_link_node. The outputs
// and six model facts below are the inputs to rb_insert_color.
tactic close_insert_slot(root: struct rb_root*, parent: struct rb_node*, slot: struct rb_node**, node: struct rb_node*) {
    consumes frame: insert_frame(root, parent);
    consumes slot[0..1];
    owns t: rb_at(node);
    requires slot[0] == node;
    requires t.model == RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty);
    requires insert_side(frame.model) == 0 implies slot == &root->rb_node;
    requires insert_side(frame.model) == 1 implies slot == &parent->rb_left;
    requires insert_side(frame.model) == 2 implies slot == &parent->rb_right;
    requires ctx_consistent(frame.model, RbTree::Empty, 0) == 1;
    requires ctx_rb(frame.model, black_height(RbTree::Empty), Color::Black) == 1;
    produces c: ctx_at(node, root);
    ensures c.model == old(frame.model);
    ensures t.model == old(t.model);
    ensures t.model != RbTree::Empty;
    ensures rb_color_bit(t.model) == 0;
    ensures ctx_holds(c.model, t.model) == 1;
    ensures is_rb(t.model) == 1;
    ensures ctx_almost_rb_insert(c.model, black_height(t.model)) == 1;
    ensures rb_tree_parent_consistent(plug(c.model, t.model)) == 1;
} by {
    reveal(rb_leaf(node, parent));
    have t.model == rb_leaf(node, parent);
    match frame.model {
        Context::Top => {
            unfold(frame);
            apply(linked_leaf_ready_for_insert(old(frame.model), node, parent));
            reveal(insert_side(Context::Top));
            have insert_side(old(frame.model)) == 0;
            have slot == &root->rb_node;
            have root->rb_node == node;
            let c = fold(ctx_at(node, root), { model: Context::Top });
        },
        Context::Left(p, gp, color, sibling, up) => {
            let { sibling: sib, up: above } = unfold(frame);
            apply(linked_leaf_ready_for_insert(old(frame.model), node, parent));
            reveal(insert_side(Context::Left(p, gp, color, sibling, up)));
            have insert_side(old(frame.model)) == 1;
            reveal(ctx_node_is(Context::Left(p, gp, color, sibling, up), parent));
            have parent == p;
            have slot == &parent->rb_left;
            have slot == &p->rb_left;
            have p->rb_left == node;
            let c = fold(ctx_at(node, root), { model: Context::Left(p, gp, color, sibling, up), sibling: sib, up: above });
        },
        Context::Right(p, gp, color, sibling, up) => {
            let { sibling: sib, up: above } = unfold(frame);
            apply(linked_leaf_ready_for_insert(old(frame.model), node, parent));
            reveal(insert_side(Context::Right(p, gp, color, sibling, up)));
            have insert_side(old(frame.model)) == 2;
            reveal(ctx_node_is(Context::Right(p, gp, color, sibling, up), parent));
            have parent == p;
            have slot == &parent->rb_right;
            have slot == &p->rb_right;
            have p->rb_right == node;
            let c = fold(ctx_at(node, root), { model: Context::Right(p, gp, color, sibling, up), sibling: sib, up: above });
        },
    }
}
