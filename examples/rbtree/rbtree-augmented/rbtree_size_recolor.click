// Recoloring changes no cached subtree count.
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_metadata.click";

function sized_recolor(tree: SizedTree, color: Color) -> SizedTree {
    match tree {
        SizedTree::Empty => SizedTree::Empty,
        SizedTree::Node(node, parent, before, value, left, right) =>
            SizedTree::Node(node, parent, color, value, left, right),
    }
}

theorem sized_recolor_observations(tree: SizedTree, shade: Color) {
    ensures sized_value(sized_recolor(tree, shade)) == sized_value(tree) by {
        match tree {
            SizedTree::Empty => {
                rewrite(tree, SizedTree::Empty);
                reveal(sized_recolor(SizedTree::Empty, shade)); close();
            },
            SizedTree::Node(node, parent, before, value, left, right) => {
                rewrite(tree, SizedTree::Node(node, parent, before, value, left, right));
                reveal(sized_recolor(SizedTree::Node(node, parent, before, value, left, right), shade));
                reveal(sized_value(SizedTree::Node(node, parent, shade, value, left, right)));
                reveal(sized_value(SizedTree::Node(node, parent, before, value, left, right))); close();
            },
        }
    }
    ensures sized_counts_valid(sized_recolor(tree, shade)) == sized_counts_valid(tree) by {
        match tree {
            SizedTree::Empty => {
                rewrite(tree, SizedTree::Empty);
                reveal(sized_recolor(SizedTree::Empty, shade)); close();
            },
            SizedTree::Node(node, parent, before, value, left, right) => {
                rewrite(tree, SizedTree::Node(node, parent, before, value, left, right));
                reveal(sized_recolor(SizedTree::Node(node, parent, before, value, left, right), shade));
                reveal(sized_counts_valid(SizedTree::Node(node, parent, shade, value, left, right)));
                reveal(sized_counts_valid(SizedTree::Node(node, parent, before, value, left, right))); close();
            },
        }
    }
    ensures sized_shape(sized_recolor(tree, shade)) == rb_recolor(sized_shape(tree), shade) by {
        match tree {
            SizedTree::Empty => {
                rewrite(tree, SizedTree::Empty);
                reveal(sized_recolor(SizedTree::Empty, shade)); reveal(sized_shape(SizedTree::Empty));
                reveal(rb_recolor(RbTree::Empty, shade)); close();
            },
            SizedTree::Node(node, parent, before, value, left, right) => {
                rewrite(tree, SizedTree::Node(node, parent, before, value, left, right));
                reveal(sized_recolor(SizedTree::Node(node, parent, before, value, left, right), shade));
                reveal(sized_shape(SizedTree::Node(node, parent, shade, value, left, right)));
                reveal(sized_shape(SizedTree::Node(node, parent, before, value, left, right)));
                reveal(rb_recolor(RbTree::Node(node, parent, before, sized_shape(left), sized_shape(right)), shade)); close();
            },
        }
    }
}

function sized_insert_fix_recolor(tree: SizedTree) -> SizedTree {
    match tree {
        SizedTree::Empty => SizedTree::Empty,
        SizedTree::Node(node, parent, before, value, left, right) =>
            SizedTree::Node(node, parent, Color::Red, value,
                sized_recolor(left, Color::Black), sized_recolor(right, Color::Black)),
    }
}

theorem sized_insert_fix_recolor_observations(tree: SizedTree) {
    ensures sized_value(sized_insert_fix_recolor(tree)) == sized_value(tree) by {
        match tree {
            SizedTree::Empty => {
                rewrite(tree, SizedTree::Empty);
                reveal(sized_insert_fix_recolor(SizedTree::Empty)); close();
            },
            SizedTree::Node(node, parent, before, value, left, right) => {
                rewrite(tree, SizedTree::Node(node, parent, before, value, left, right));
                reveal(sized_insert_fix_recolor(SizedTree::Node(node, parent, before, value, left, right)));
                reveal(sized_value(SizedTree::Node(node, parent, Color::Red, value, sized_recolor(left, Color::Black), sized_recolor(right, Color::Black))));
                reveal(sized_value(SizedTree::Node(node, parent, before, value, left, right))); close();
            },
        }
    }
    ensures sized_counts_valid(sized_insert_fix_recolor(tree)) == sized_counts_valid(tree) by {
        match tree {
            SizedTree::Empty => {
                rewrite(tree, SizedTree::Empty);
                reveal(sized_insert_fix_recolor(SizedTree::Empty)); close();
            },
            SizedTree::Node(node, parent, before, value, left, right) => {
                apply(sized_recolor_observations(left, Color::Black));
                apply(sized_recolor_observations(right, Color::Black));
                rewrite(tree, SizedTree::Node(node, parent, before, value, left, right));
                reveal(sized_insert_fix_recolor(SizedTree::Node(node, parent, before, value, left, right)));
                rewrite(sized_insert_fix_recolor(SizedTree::Node(node, parent, before, value, left, right)), SizedTree::Node(node, parent, Color::Red, value, sized_recolor(left, Color::Black), sized_recolor(right, Color::Black)));
                reveal(sized_counts_valid(SizedTree::Node(node, parent, Color::Red, value, sized_recolor(left, Color::Black), sized_recolor(right, Color::Black))));
                rewrite(sized_counts_valid(SizedTree::Node(node, parent, Color::Red, value, sized_recolor(left, Color::Black), sized_recolor(right, Color::Black))), if to_integer(value) == 1 + to_integer(sized_value(sized_recolor(left, Color::Black))) + to_integer(sized_value(sized_recolor(right, Color::Black))) { if sized_counts_valid(sized_recolor(left, Color::Black)) == 1 { if sized_counts_valid(sized_recolor(right, Color::Black)) == 1 { 1 } else { 0 } } else { 0 } } else { 0 });
                reveal(sized_counts_valid(SizedTree::Node(node, parent, before, value, left, right)));
                rewrite(sized_counts_valid(SizedTree::Node(node, parent, before, value, left, right)), if to_integer(value) == 1 + to_integer(sized_value(left)) + to_integer(sized_value(right)) { if sized_counts_valid(left) == 1 { if sized_counts_valid(right) == 1 { 1 } else { 0 } } else { 0 } } else { 0 });
                rewrite(sized_value(sized_recolor(left, Color::Black)), sized_value(left));
                rewrite(sized_value(sized_recolor(right, Color::Black)), sized_value(right));
                rewrite(sized_counts_valid(sized_recolor(left, Color::Black)), sized_counts_valid(left));
                rewrite(sized_counts_valid(sized_recolor(right, Color::Black)), sized_counts_valid(right));
                close();
            },
        }
    }
    ensures sized_shape(sized_insert_fix_recolor(tree)) == rb_insert_fix_recolor(sized_shape(tree)) by {
        match tree {
            SizedTree::Empty => {
                rewrite(tree, SizedTree::Empty);
                reveal(sized_insert_fix_recolor(SizedTree::Empty)); reveal(sized_shape(SizedTree::Empty));
                reveal(rb_insert_fix_recolor(RbTree::Empty));
                reveal(rb_recolor_right(RbTree::Empty, Color::Black));
                reveal(rb_recolor_left(RbTree::Empty, Color::Black));
                reveal(rb_recolor(RbTree::Empty, Color::Red)); close();
            },
            SizedTree::Node(node, parent, before, value, left, right) => {
                apply(sized_recolor_observations(left, Color::Black));
                apply(sized_recolor_observations(right, Color::Black));
                rewrite(tree, SizedTree::Node(node, parent, before, value, left, right));
                reveal(sized_insert_fix_recolor(SizedTree::Node(node, parent, before, value, left, right)));
                reveal(sized_shape(SizedTree::Node(node, parent, Color::Red, value, sized_recolor(left, Color::Black), sized_recolor(right, Color::Black))));
                reveal(sized_shape(SizedTree::Node(node, parent, before, value, left, right)));
                reveal(rb_insert_fix_recolor(RbTree::Node(node, parent, before, sized_shape(left), sized_shape(right))));
                reveal(rb_recolor_right(RbTree::Node(node, parent, before, sized_shape(left), sized_shape(right)), Color::Black));
                reveal(rb_recolor_left(RbTree::Node(node, parent, before, sized_shape(left), rb_recolor(sized_shape(right), Color::Black)), Color::Black));
                reveal(rb_recolor(RbTree::Node(node, parent, before, rb_recolor(sized_shape(left), Color::Black), rb_recolor(sized_shape(right), Color::Black)), Color::Red));
                close();
            },
        }
    }
}
