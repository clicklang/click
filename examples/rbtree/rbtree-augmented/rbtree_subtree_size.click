import "../rbtree-model/rbtree_model.click";

// Mathematical sizes; a C representation must separately prove its range bound.
function rb_subtree_size(tree: RbTree) -> Integer
    decreases tree
{
    match tree {
        RbTree::Empty => 0,
        RbTree::Node(node, parent, color, left, right) =>
            rb_subtree_size(left) + rb_subtree_size(right) + 1,
    }
}

theorem rb_subtree_size_nonnegative(tree: RbTree) {
    ensures rb_subtree_size(tree) >= 0 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => { reveal(rb_subtree_size(RbTree::Empty)); close(); },
            RbTree::Node(node, parent, color, left, right) => {
                apply(ih(left)); apply(ih(right));
                reveal(rb_subtree_size(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_subtree_size(RbTree::Node(node, parent, color, left, right)), rb_subtree_size(left) + rb_subtree_size(right) + 1);
                deduce(rb_subtree_size(left) >= 0, rb_subtree_size(right) >= 0);
            },
        }
    }
}

theorem rb_subtree_size_reparent(tree: RbTree, parent: struct rb_node*) {
    ensures rb_subtree_size(rb_reparent(tree, parent)) == rb_subtree_size(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => { reveal(rb_reparent(RbTree::Empty, parent)); close(); },
            RbTree::Node(node, before, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, before, color, left, right), parent));
                reveal(rb_subtree_size(RbTree::Node(node, parent, color, left, right)));
                reveal(rb_subtree_size(RbTree::Node(node, before, color, left, right)));
                close();
            },
        }
    }
}

// The promoted node copies the old root's summary; the demoted node recomputes.
theorem rb_subtree_size_rotate_left(node: struct rb_node*, parent: struct rb_node*,
    pivot: struct rb_node*, color: Color, pivot_color: Color,
    a: RbTree, b: RbTree, c: RbTree) {
    ensures rb_subtree_size(rb_rotate_left(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c)))) == rb_subtree_size(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c))) by {
        reveal(rb_rotate_left(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c))));
        rewrite(rb_rotate_left(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c))), RbTree::Node(pivot, parent, pivot_color, RbTree::Node(node, pivot, color, a, rb_reparent(b, node)), c));
        reveal(rb_subtree_size(RbTree::Node(pivot, parent, pivot_color, RbTree::Node(node, pivot, color, a, rb_reparent(b, node)), c)));
        rewrite(rb_subtree_size(RbTree::Node(pivot, parent, pivot_color, RbTree::Node(node, pivot, color, a, rb_reparent(b, node)), c)), rb_subtree_size(RbTree::Node(node, pivot, color, a, rb_reparent(b, node))) + rb_subtree_size(c) + 1);
        reveal(rb_subtree_size(RbTree::Node(node, pivot, color, a, rb_reparent(b, node))));
        rewrite(rb_subtree_size(RbTree::Node(node, pivot, color, a, rb_reparent(b, node))), rb_subtree_size(a) + rb_subtree_size(rb_reparent(b, node)) + 1);
        reveal(rb_subtree_size(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c))));
        rewrite(rb_subtree_size(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c))), rb_subtree_size(a) + rb_subtree_size(RbTree::Node(pivot, node, pivot_color, b, c)) + 1);
        reveal(rb_subtree_size(RbTree::Node(pivot, node, pivot_color, b, c)));
        rewrite(rb_subtree_size(RbTree::Node(pivot, node, pivot_color, b, c)), rb_subtree_size(b) + rb_subtree_size(c) + 1);
        apply(rb_subtree_size_reparent(b, node));
        rewrite(rb_subtree_size(rb_reparent(b, node)), rb_subtree_size(b));
        deduce();
    }
    ensures rb_subtree_size(rb_left(rb_rotate_left(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c))))) == rb_subtree_size(a) + rb_subtree_size(b) + 1 by {
        reveal(rb_rotate_left(RbTree::Node(node, parent, color, a, RbTree::Node(pivot, node, pivot_color, b, c))));
        reveal(rb_left(RbTree::Node(pivot, parent, pivot_color, RbTree::Node(node, pivot, color, a, rb_reparent(b, node)), c)));
        reveal(rb_subtree_size(RbTree::Node(node, pivot, color, a, rb_reparent(b, node))));
        apply(rb_subtree_size_reparent(b, node));
        close();
    }
}

// The promoted node copies the old root's summary; the demoted node recomputes.
theorem rb_subtree_size_rotate_right(node: struct rb_node*, parent: struct rb_node*,
    pivot: struct rb_node*, color: Color, pivot_color: Color,
    a: RbTree, b: RbTree, c: RbTree) {
    ensures rb_subtree_size(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c))) == rb_subtree_size(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c)) by {
        reveal(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c)));
        rewrite(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c)), RbTree::Node(pivot, parent, pivot_color, a, RbTree::Node(node, pivot, color, rb_reparent(b, node), c)));
        reveal(rb_subtree_size(RbTree::Node(pivot, parent, pivot_color, a, RbTree::Node(node, pivot, color, rb_reparent(b, node), c))));
        rewrite(rb_subtree_size(RbTree::Node(pivot, parent, pivot_color, a, RbTree::Node(node, pivot, color, rb_reparent(b, node), c))), rb_subtree_size(a) + rb_subtree_size(RbTree::Node(node, pivot, color, rb_reparent(b, node), c)) + 1);
        reveal(rb_subtree_size(RbTree::Node(node, pivot, color, rb_reparent(b, node), c)));
        rewrite(rb_subtree_size(RbTree::Node(node, pivot, color, rb_reparent(b, node), c)), rb_subtree_size(rb_reparent(b, node)) + rb_subtree_size(c) + 1);
        reveal(rb_subtree_size(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c)));
        rewrite(rb_subtree_size(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c)), rb_subtree_size(RbTree::Node(pivot, node, pivot_color, a, b)) + rb_subtree_size(c) + 1);
        reveal(rb_subtree_size(RbTree::Node(pivot, node, pivot_color, a, b)));
        rewrite(rb_subtree_size(RbTree::Node(pivot, node, pivot_color, a, b)), rb_subtree_size(a) + rb_subtree_size(b) + 1);
        apply(rb_subtree_size_reparent(b, node));
        rewrite(rb_subtree_size(rb_reparent(b, node)), rb_subtree_size(b));
        deduce();
    }
    ensures rb_subtree_size(rb_right(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c)))) == rb_subtree_size(b) + rb_subtree_size(c) + 1 by {
        reveal(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Node(pivot, node, pivot_color, a, b), c)));
        reveal(rb_right(RbTree::Node(pivot, parent, pivot_color, a, RbTree::Node(node, pivot, color, rb_reparent(b, node), c))));
        reveal(rb_subtree_size(RbTree::Node(node, pivot, color, rb_reparent(b, node), c)));
        apply(rb_subtree_size_reparent(b, node));
        close();
    }
}
