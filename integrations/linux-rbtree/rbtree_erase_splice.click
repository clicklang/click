import "rbtree_model.click";

// The minimum's identity, original color, and right child. The parent is
// deliberately absent: moving the right subtree changes only that payload.
spec enum RbMinimum {
    Absent,
    Found(struct rb_node*, Color, RbTree),
}

function rb_minimum(tree: RbTree) -> RbMinimum
    decreases tree
{
    match tree {
        RbTree::Empty => RbMinimum::Absent,
        RbTree::Node(node, parent, color, left, right) => match left {
            RbTree::Empty => RbMinimum::Found(node, color, right),
            RbTree::Node(a, b, c, l, r) => rb_minimum(left),
        },
    }
}

// This accumulator is the context carried by the C successor descent loop.
// At an immediate successor no frame is pushed. At a deeper successor the
// nearest Left frame identifies the parent whose left link becomes empty.
function rb_min_context(tree: RbTree, up: Context) -> Context
    decreases tree
{
    match tree {
        RbTree::Empty => up,
        RbTree::Node(node, parent, color, left, right) => match left {
            RbTree::Empty => up,
            RbTree::Node(a, b, c, l, r) =>
                rb_min_context(left, Context::Left(node, parent, color, right, up)),
        },
    }
}

theorem rb_reparent_twice(tree: RbTree, first: struct rb_node*, last: struct rb_node*) {
    ensures rb_reparent(rb_reparent(tree, first), last) == rb_reparent(tree, last) by {
        let tree_cases = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, first));
                rewrite(rb_reparent(RbTree::Empty, first), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), first));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), first), RbTree::Node(node, first, color, left, right));
                reveal(rb_reparent(RbTree::Node(node, first, color, left, right), last));
                rewrite(rb_reparent(RbTree::Node(node, first, color, left, right), last), RbTree::Node(node, last, color, left, right));
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), last));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), last), RbTree::Node(node, last, color, left, right));
                close();
            }
        }
    }
}

theorem rb_reparent_preserves_color(tree: RbTree, parent: struct rb_node*) {
    ensures rb_color(rb_reparent(tree, parent)) == rb_color(tree) by {
        let tree_cases = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, parent));
                rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty());
                close();
            }
            RbTree::Node(node, old_parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, old_parent, color, left, right), parent));
                rewrite(rb_reparent(RbTree::Node(node, old_parent, color, left, right), parent), RbTree::Node(node, parent, color, left, right));
                reveal(rb_color(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_color(RbTree::Node(node, parent, color, left, right)), color);
                reveal(rb_color(RbTree::Node(node, old_parent, color, left, right)));
                rewrite(rb_color(RbTree::Node(node, old_parent, color, left, right)), color);
                close();
            }
        }
    }
}

theorem rb_minimum_reparent(tree: RbTree, new_parent: struct rb_node*) {
    ensures rb_minimum(rb_reparent(tree, new_parent)) == rb_minimum(tree) by {
        let tree_cases = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent), RbTree::Node(node, new_parent, color, left, right));
                reveal(rb_minimum(RbTree::Node(node, parent, color, left, right)));
                reveal(rb_minimum(RbTree::Node(node, new_parent, color, left, right)));
                close();
            }
        }
    }
}

theorem rb_remove_min_node_reparent(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree, new_parent: struct rb_node*) {
    ensures rb_remove_min(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent))
        == rb_reparent(rb_remove_min(RbTree::Node(node, parent, color, left, right)), new_parent) by {
        let left_cases = induct(left);
        match left {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, RbTree::Empty, right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, RbTree::Empty, right), new_parent), RbTree::Node(node, new_parent, color, RbTree::Empty(), right));
                reveal(rb_remove_min(RbTree::Node(node, new_parent, color, RbTree::Empty, right)));
                rewrite(rb_remove_min(RbTree::Node(node, new_parent, color, RbTree::Empty, right)), rb_reparent(right, new_parent));
                reveal(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                rewrite(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)), rb_reparent(right, parent));
                apply(rb_reparent_twice(right, parent, new_parent));
                rewrite(rb_reparent(rb_reparent(right, parent), new_parent), rb_reparent(right,
                    new_parent));
                close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right), new_parent), RbTree::Node(node, new_parent, color, RbTree::Node(a, b, c, l, r), right));
                reveal(rb_remove_min(RbTree::Node(node, new_parent, color,
                    RbTree::Node(a, b, c, l, r), right)));
                rewrite(rb_remove_min(RbTree::Node(node, new_parent, color,
                    RbTree::Node(a, b, c, l, r), right)), RbTree::Node(node, new_parent, color, rb_remove_min(RbTree::Node(a, b, c, l, r)), right));
                reveal(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)));
                rewrite(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)), RbTree::Node(node, parent, color, rb_remove_min(RbTree::Node(a, b, c, l, r)), right));
                reveal(rb_reparent(RbTree::Node(node, parent, color,
                    rb_remove_min(RbTree::Node(a, b, c, l, r)), right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color,
                    rb_remove_min(RbTree::Node(a, b, c, l, r)), right), new_parent), RbTree::Node(node, new_parent, color, rb_remove_min(RbTree::Node(a, b, c, l, r)), right));
                close();
            }
        }
    }
}

theorem rb_remove_min_reparent(tree: RbTree, new_parent: struct rb_node*) {
    ensures rb_remove_min(rb_reparent(tree, new_parent))
        == rb_reparent(rb_remove_min(tree), new_parent) by {
        let tree_cases = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                reveal(rb_remove_min(RbTree::Empty));
                rewrite(rb_remove_min(RbTree::Empty), RbTree::Empty());
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_remove_min_node_reparent(node, parent, color, left, right, new_parent));
                close();
            }
        }
    }
}

theorem rb_min_list_nonempty_left(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree) {
    requires not(left == RbTree::Empty);

    ensures rb_min_list(RbTree::Node(node, parent, color, left, right)) == rb_min_list(left) by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                have RbTree::Empty == RbTree::Empty;
                close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_min_list(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)));
                rewrite(rb_min_list(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)), rb_min_list(RbTree::Node(a, b, c, l, r)));
                close();
            }
        }
    }
}

theorem rb_remove_min_nonempty_left(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree) {
    requires not(left == RbTree::Empty);

    ensures rb_remove_min(RbTree::Node(node, parent, color, left, right)) == RbTree::Node(node, parent,
        color, rb_remove_min(left), right) by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                have RbTree::Empty == RbTree::Empty;
                close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)));
                rewrite(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)), RbTree::Node(node, parent, color, rb_remove_min(RbTree::Node(a, b, c, l, r)), right));
                close();
            }
        }
    }
}

theorem rb_minimum_nonempty_left(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree) {
    requires not(left == RbTree::Empty);

    ensures rb_minimum(RbTree::Node(node, parent, color, left, right)) == rb_minimum(left) by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                have RbTree::Empty == RbTree::Empty;
                close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_minimum(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)));
                rewrite(rb_minimum(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)), rb_minimum(RbTree::Node(a, b, c, l, r)));
                close();
            }
        }
    }
}

theorem rb_min_context_nonempty_left(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree, up: Context) {
    requires not(left == RbTree::Empty);

    ensures rb_min_context(RbTree::Node(node, parent, color, left, right), up) == rb_min_context(left,
        Context::Left(node, parent, color, right, up)) by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                have RbTree::Empty == RbTree::Empty;
                close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_min_context(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right), up));
                rewrite(rb_min_context(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right), up), rb_min_context(RbTree::Node(a, b, c, l, r), Context::Left(node, parent, color, right, up)));
                close();
            }
        }
    }
}

theorem rb_minimum_list(tree: RbTree, successor: struct rb_node*, color: Color, child: RbTree) {
    requires rb_minimum(tree) == RbMinimum::Found(successor, color, child);

    ensures rb_min_list(tree) == List::Cons(successor, List::Nil) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                have rb_minimum(RbTree::Empty) != RbMinimum::Found(successor, color, child);
                close();
            }
            RbTree::Node(node, parent, ncolor, left, right) => {
                if left == RbTree::Empty {
                    have rb_minimum(RbTree::Node(node, parent, ncolor, left, right))
                        == RbMinimum::Found(node, ncolor, right) by {
                        rewrite(left, RbTree::Empty);
                        reveal(rb_minimum(RbTree::Node(node, parent, ncolor, RbTree::Empty, right)));
                        rewrite(rb_minimum(RbTree::Node(node, parent, ncolor, RbTree::Empty, right)), RbMinimum::Found(node, ncolor, right));
                        close();
                    }
                    have RbMinimum::Found(node, ncolor, right)
                        == RbMinimum::Found(successor, color, child) by {
                        rewrite(RbMinimum::Found(node, ncolor, right), rb_minimum(RbTree::Node(node, parent, ncolor, left, right)));
                        close();
                    }
                    have node == successor;
                    rewrite(left, RbTree::Empty);
                    reveal(rb_min_list(RbTree::Node(node, parent, ncolor, RbTree::Empty, right)));
                    rewrite(rb_min_list(RbTree::Node(node, parent, ncolor, RbTree::Empty, right)), List<struct rb_node*>::Cons(node, List<struct rb_node*>::Nil()));
                    rewrite(node, successor);
                    close();
                } else {
                    have rb_minimum(RbTree::Node(node, parent, ncolor, left, right))
                        == rb_minimum(left) by {
                        apply(rb_minimum_nonempty_left(node, parent, ncolor, left, right));
                        close();
                    }
                    apply(ih(left, successor, color, child));
                    apply(rb_min_list_nonempty_left(node, parent, ncolor, left, right));
                    rewrite(rb_min_list(RbTree::Node(node, parent, ncolor, left, right)), rb_min_list(left));
                    close();
                }
            }
        }
    }
}

theorem rb_minimum_child_empty_left(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree,
        successor: struct rb_node*, min_color: Color, child: RbTree) {
    requires left == RbTree::Empty;
    requires rb_minimum(RbTree::Node(node, parent, color, left, right))
        == RbMinimum::Found(successor, min_color, child);
    ensures RbMinimum::Found(node, color, right)
        == RbMinimum::Found(successor, min_color, child) by {
        have rb_minimum(RbTree::Node(node, parent, color, left, right))
            == RbMinimum::Found(node, color, right) by {
            rewrite(left, RbTree::Empty);
            reveal(rb_minimum(RbTree::Node(node, parent, color, RbTree::Empty, right)));
            rewrite(rb_minimum(RbTree::Node(node, parent, color, RbTree::Empty, right)), RbMinimum::Found(node, color, right));
            close();
        }
        rewrite(RbMinimum::Found(node, color, right), rb_minimum(RbTree::Node(node, parent, color, left, right)));
        close();
    }
}

theorem rb_minimum_empty_left(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree,
        successor: struct rb_node*, min_color: Color) {
    requires left == RbTree::Empty;
    requires rb_minimum(RbTree::Node(node, parent, color, left, right))
        == RbMinimum::Found(successor, min_color, RbTree::Empty);

    ensures RbMinimum::Found(node, color, right)
        == RbMinimum::Found(successor, min_color, RbTree::Empty) by {
        have rb_minimum(RbTree::Node(node, parent, color, left, right))
            == RbMinimum::Found(node, color, right) by {
            rewrite(left, RbTree::Empty);
            reveal(rb_minimum(RbTree::Node(node, parent, color, RbTree::Empty, right)));
            rewrite(rb_minimum(RbTree::Node(node, parent, color, RbTree::Empty, right)), RbMinimum::Found(node, color, right));
            close();
        }
        rewrite(RbMinimum::Found(node, color, right), rb_minimum(RbTree::Node(node, parent, color, left, right)));
        close();
    }
}

theorem rb_min_context_cut_leaf(tree: RbTree, up: Context, successor: struct rb_node*, min_color: Color) {
    requires rb_minimum(tree) == RbMinimum::Found(successor, min_color, RbTree::Empty);

    ensures plug(rb_min_context(tree, up), RbTree::Empty) == plug(up, rb_remove_min(tree)) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                have not(rb_minimum(RbTree::Empty) == RbMinimum::Found(successor, min_color, RbTree::Empty))
                    by {
                    reveal(rb_minimum(RbTree::Empty));
                    rewrite(rb_minimum(RbTree::Empty), RbMinimum::Absent());
                    close();
                }
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                if left == RbTree::Empty {
                    apply(rb_minimum_empty_left(node, parent, color, left, right, successor, min_color));
                    have right == RbTree::Empty;
                    rewrite(left, RbTree::Empty);
                    reveal(rb_min_context(RbTree::Node(node, parent, color, RbTree::Empty, right), up));
                    rewrite(rb_min_context(RbTree::Node(node, parent, color, RbTree::Empty, right), up), up);
                    reveal(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                    rewrite(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)), rb_reparent(right, parent));
                    rewrite(right, RbTree::Empty);
                    reveal(rb_reparent(RbTree::Empty, parent));
                    rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty());
                    close();
                } else {
                    apply(rb_minimum_nonempty_left(node, parent, color, left, right));
                    apply(ih(left, Context::Left(node, parent, color, right, up), successor, min_color));
                    apply(rb_remove_min_nonempty_left(node, parent, color, left, right));
                    rewrite(rb_remove_min(RbTree::Node(node, parent, color, left, right)), RbTree::Node(node, parent, color, rb_remove_min(left), right));
                    apply(rb_min_context_nonempty_left(node, parent, color, left, right, up));
                    rewrite(rb_min_context(RbTree::Node(node, parent, color, left, right), up), rb_min_context(left, Context::Left(node, parent, color, right, up)));
                    rewrite(plug(rb_min_context(left, Context::Left(node, parent, color, right, up)),
                        RbTree::Empty), plug(Context::Left(node, parent, color, right, up), rb_remove_min(left)));
                    reveal(plug(Context::Left(node, parent, color, right, up), rb_remove_min(left)));
                    rewrite(plug(Context::Left(node, parent, color, right, up), rb_remove_min(left)), plug(up, RbTree::Node(node, parent, color, rb_remove_min(left), right)));
                    close();
                }
            }
        }
    }
}

theorem rb_min_context_child(tree: RbTree, up: Context, successor: struct rb_node*, min_color: Color, child: RbTree) {
    requires rb_minimum(tree) == RbMinimum::Found(successor, min_color, child);
    requires is_rb(tree) == 1;
    requires ctx_rb(up, black_height(tree), rb_color(tree)) == 1;

    ensures ctx_rb(rb_min_context(tree, up), frame_black_height(min_color, Nat::Zero), min_color) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                have not(rb_minimum(RbTree::Empty) == RbMinimum::Found(successor, min_color,
                    child)) by {
                    reveal(rb_minimum(RbTree::Empty));
                    rewrite(rb_minimum(RbTree::Empty), RbMinimum::Absent());
                    close();
                }
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                if left == RbTree::Empty {
                    apply(rb_minimum_child_empty_left(node, parent, color, left, right, successor, min_color, child));
                    have color == min_color;
                    apply(black_height_node_frame(node, parent, color, left, right));
                    have black_height(RbTree::Node(node, parent, color, left, right))
                        == frame_black_height(min_color, Nat::Zero) by {
                        rewrite(black_height(RbTree::Node(node, parent, color, left, right)), frame_black_height(color, black_height(left)));
                        rewrite(color, min_color);
                        rewrite(left, RbTree::Empty);
                        reveal(black_height(RbTree::Empty));
                        rewrite(black_height(RbTree::Empty), Nat::Zero());
                        close();
                    }
                    have rb_color(RbTree::Node(node, parent, color, left, right)) == min_color;
                    rewrite(left, RbTree::Empty);
                    reveal(rb_min_context(RbTree::Node(node, parent, color, RbTree::Empty, right), up));
                    rewrite(rb_min_context(RbTree::Node(node, parent, color, RbTree::Empty, right), up), up);
                    close();
                } else {
                    apply(rb_minimum_nonempty_left(node, parent, color, left, right));
                    apply(is_rb_node_left(node, parent, color, left, right));
                    apply(is_rb_node_right(node, parent, color, left, right));
                    apply(is_rb_node_black_heights(node, parent, color, left, right));
                    apply(is_rb_node_colors(node, parent, color, left, right));
                    apply(black_height_node_frame(node, parent, color, left, right));
                    apply(rb_color_node(node, parent, color, left, right));
                    have ctx_rb(up, black_height(RbTree::Node(node, parent, color, left, right)),
                            rb_color(RbTree::Node(node, parent, color, left, right)))
                        == ctx_rb(up, frame_black_height(color, black_height(left)), color) by {
                        rewrite(black_height(RbTree::Node(node, parent, color, left, right)), frame_black_height(color, black_height(left)));
                        rewrite(rb_color(RbTree::Node(node, parent, color, left, right)), color);
                        close();
                    }
                    have ctx_rb(up, frame_black_height(color, black_height(left)), color) == 1;
                    apply(ctx_rb_left_frame(node, parent, color, right, up, black_height(left),
                        rb_color(left)));
                    apply(ih(left, Context::Left(node, parent, color, right, up), successor, min_color, child));
                    apply(rb_min_context_nonempty_left(node, parent, color, left, right, up));
                    rewrite(rb_min_context(RbTree::Node(node, parent, color, left, right), up), rb_min_context(left, Context::Left(node, parent, color, right, up)));
                    close();
                }
            }
        }
    }
}


theorem rb_min_context_leaf(tree: RbTree, up: Context, successor: struct rb_node*, min_color: Color) {
    requires rb_minimum(tree) == RbMinimum::Found(successor, min_color, RbTree::Empty);
    requires is_rb(tree) == 1;
    requires ctx_rb(up, black_height(tree), rb_color(tree)) == 1;
    ensures ctx_rb(rb_min_context(tree, up), frame_black_height(min_color, Nat::Zero), min_color) == 1 by {
        apply(rb_min_context_child(tree, up, successor, min_color, RbTree::Empty)); close();
    }
}

theorem rb_min_context_black_deficit(tree: RbTree, up: Context, successor: struct rb_node*) {
    requires rb_minimum(tree) == RbMinimum::Found(successor, Color::Black, RbTree::Empty);
    requires is_rb(tree) == 1;
    requires ctx_rb(up, black_height(tree), rb_color(tree)) == 1;
    ensures ctx_rb(rb_min_context(tree, up), Nat::Succ(Nat::Zero), Color::Black) == 1 by {
        apply(rb_min_context_leaf(tree, up, successor, Color::Black));
        reveal(frame_black_height(Color::Black, Nat::Zero));
        rewrite(Nat::Succ(Nat::Zero), frame_black_height(Color::Black, Nat::Zero));
        close();
    }
}

theorem rb_min_context_red_exit(tree: RbTree, up: Context, successor: struct rb_node*) {
    requires rb_minimum(tree) == RbMinimum::Found(successor, Color::Red, RbTree::Empty);
    requires is_rb(tree) == 1;
    requires ctx_rb(up, black_height(tree), rb_color(tree)) == 1;
    ensures ctx_rb(rb_min_context(tree, up), Nat::Zero, Color::Black) == 1 by {
        apply(rb_min_context_leaf(tree, up, successor, Color::Red));
        reveal(frame_black_height(Color::Red, Nat::Zero));
        have ctx_rb(rb_min_context(tree, up), Nat::Zero(), Color::Red()) == 1;
        apply(ctx_rb_black_focus(rb_min_context(tree, up), Nat::Zero, Color::Red));
        close();
    }
}

function rb_successor_splice(successor: struct rb_node*, parent: struct rb_node*,
                             color: Color, left: RbTree, right: RbTree) -> RbTree {
    RbTree::Node(successor, parent, color, rb_reparent(left, successor),
        rb_reparent(rb_remove_min(right), successor))
}

function rb_successor_context(successor: struct rb_node*, parent: struct rb_node*,
                              color: Color, left: RbTree, right: RbTree, up: Context) -> Context {
    rb_min_context(rb_reparent(right, successor),
        Context::Right(successor, parent, color, rb_reparent(left, successor), up))
}

theorem ctx_rb_node_right_summary(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree, up: Context) {
    requires is_rb(RbTree::Node(node, parent, color, left, right)) == 1;
    requires ctx_rb(up, black_height(RbTree::Node(node, parent, color, left, right)),
        rb_color(RbTree::Node(node, parent, color, left, right))) == 1;

    ensures ctx_rb(up, frame_black_height(color, black_height(right)), color) == 1 by {
        apply(black_height_node_frame(node, parent, color, left, right));
        apply(rb_color_node(node, parent, color, left, right));
        apply(is_rb_node_black_heights(node, parent, color, left, right));
        have ctx_rb(up, black_height(RbTree::Node(node, parent, color, left, right)),
                rb_color(RbTree::Node(node, parent, color, left, right)))
            == ctx_rb(up, frame_black_height(color, black_height(right)), color) by {
            rewrite(black_height(RbTree::Node(node, parent, color, left, right)), frame_black_height(color, black_height(left)));
            rewrite(rb_color(RbTree::Node(node, parent, color, left, right)), color);
            rewrite(black_height(left), black_height(right));
            close();
        }
        rewrite(ctx_rb(up, frame_black_height(color, black_height(right)), color), ctx_rb(up, black_height(RbTree::Node(node, parent, color, left, right)),
                rb_color(RbTree::Node(node, parent, color, left, right))));
        close();
    }
}

theorem ctx_rb_successor_right(erased: struct rb_node*, successor: struct rb_node*,
        parent: struct rb_node*, color: Color, left: RbTree, right: RbTree, up: Context) {
    requires is_rb(RbTree::Node(erased, parent, color, left, right)) == 1;
    requires ctx_rb(up, black_height(RbTree::Node(erased, parent, color, left, right)),
        rb_color(RbTree::Node(erased, parent, color, left, right))) == 1;

    ensures ctx_rb(Context::Right(successor, parent, color, rb_reparent(left, successor), up),
        black_height(rb_reparent(right, successor)), rb_color(rb_reparent(right, successor))) == 1 by {
        apply(is_rb_node_left(erased, parent, color, left, right));
        apply(is_rb_node_black_heights(erased, parent, color, left, right));
        apply(is_rb_node_colors(erased, parent, color, left, right));
        apply(ctx_rb_node_right_summary(erased, parent, color, left, right, up));
        apply(rb_reparent_preserves_is_rb(left, successor));
        apply(rb_reparent_preserves_black_height(left, successor));
        apply(rb_reparent_preserves_black_height(right, successor));
        apply(rb_reparent_preserves_color(left, successor));
        apply(rb_reparent_preserves_color(right, successor));
        have is_rb(rb_reparent(left, successor)) == 1;
        have black_height(rb_reparent(left, successor)) == black_height(rb_reparent(right, successor)) by {
            rewrite(black_height(rb_reparent(left, successor)), black_height(left));
            rewrite(black_height(rb_reparent(right, successor)), black_height(right));
            close();
        }
        have node_color_ok(color, rb_color(rb_reparent(left, successor)),
            rb_color(rb_reparent(right, successor))) == 1 by {
            rewrite(rb_color(rb_reparent(left, successor)), rb_color(left));
            rewrite(rb_color(rb_reparent(right, successor)), rb_color(right));
            close();
        }
        have ctx_rb(up, frame_black_height(color, black_height(rb_reparent(right, successor))), color) == 1
            by {
            rewrite(black_height(rb_reparent(right, successor)), black_height(right));
            close();
        }
        apply(ctx_rb_right_frame(successor, parent, color, rb_reparent(left, successor), up,
            black_height(rb_reparent(right, successor)), rb_color(rb_reparent(right, successor))));
        close();
    }
}

theorem rb_successor_splice_cut(successor: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree, up: Context, min_color: Color) {
    requires rb_minimum(right) == RbMinimum::Found(successor, min_color, RbTree::Empty);

    ensures plug(rb_successor_context(successor, parent, color, left, right, up), RbTree::Empty)
        == plug(up, rb_successor_splice(successor, parent, color, left, right)) by {
        apply(rb_minimum_reparent(right, successor));
        have rb_minimum(rb_reparent(right, successor))
            == RbMinimum::Found(successor, min_color, RbTree::Empty) by {
            rewrite(rb_minimum(rb_reparent(right, successor)), rb_minimum(right));
            close();
        }
        apply(rb_min_context_cut_leaf(rb_reparent(right, successor),
            Context::Right(successor, parent, color, rb_reparent(left, successor), up),
            successor, min_color));
        apply(rb_remove_min_reparent(right, successor));
        reveal(rb_successor_context(successor, parent, color, left, right, up));
        rewrite(rb_successor_context(successor, parent, color, left, right, up), rb_min_context(rb_reparent(right, successor), Context::Right(successor, parent, color, rb_reparent(left, successor), up)));
        rewrite(plug(rb_min_context(rb_reparent(right, successor),
                Context::Right(successor, parent, color, rb_reparent(left, successor), up)), RbTree::Empty), plug(Context::Right(successor, parent, color, rb_reparent(left, successor), up),
                rb_remove_min(rb_reparent(right, successor))));
        reveal(plug(Context::Right(successor, parent, color, rb_reparent(left, successor), up),
            rb_remove_min(rb_reparent(right, successor))));
        rewrite(plug(Context::Right(successor, parent, color, rb_reparent(left, successor), up),
            rb_remove_min(rb_reparent(right, successor))), plug(up, RbTree::Node(successor, parent, color, rb_reparent(left, successor), rb_remove_min(rb_reparent(right, successor)))));
        rewrite(rb_remove_min(rb_reparent(right, successor)), rb_reparent(rb_remove_min(right),
            successor));
        reveal(rb_successor_splice(successor, parent, color, left, right));
        rewrite(rb_successor_splice(successor, parent, color, left, right), RbTree::Node(successor, parent, color, rb_reparent(left, successor), rb_reparent(rb_remove_min(right), successor)));
        close();
    }
}

// The black-successor/no-right-child branch of __rb_erase_augmented.
// The result is deliberately a deficit context, not a red-black whole tree.
theorem rb_erase_black_successor_splice(erased: struct rb_node*, successor: struct rb_node*,
        parent: struct rb_node*, color: Color, left: RbTree, right: RbTree,
        up: Context, root_parent: struct rb_node*) {
    requires rb_minimum(right) == RbMinimum::Found(successor, Color::Black, RbTree::Empty);
    requires is_rb(RbTree::Node(erased, parent, color, left, right)) == 1;
    requires ctx_rb(up, black_height(RbTree::Node(erased, parent, color, left, right)),
        rb_color(RbTree::Node(erased, parent, color, left, right))) == 1;
    requires ctx_consistent(up, RbTree::Node(erased, parent, color, left, right), root_parent) == 1;

    ensures ctx_rb(rb_successor_context(successor, parent, color, left, right, up),
        Nat::Succ(Nat::Zero), Color::Black) == 1 by {
        apply(ctx_rb_successor_right(erased, successor, parent, color, left, right, up));
        apply(is_rb_node_right(erased, parent, color, left, right));
        apply(rb_reparent_preserves_is_rb(right, successor));
        apply(rb_minimum_reparent(right, successor));
        have rb_minimum(rb_reparent(right, successor))
            == RbMinimum::Found(successor, Color::Black, RbTree::Empty) by {
            rewrite(rb_minimum(rb_reparent(right, successor)), rb_minimum(right));
            close();
        }
        have is_rb(rb_reparent(right, successor)) == 1;
        apply(rb_min_context_black_deficit(rb_reparent(right, successor),
            Context::Right(successor, parent, color, rb_reparent(left, successor), up), successor));
        reveal(rb_successor_context(successor, parent, color, left, right, up));
        rewrite(rb_successor_context(successor, parent, color, left, right, up), rb_min_context(rb_reparent(right, successor), Context::Right(successor, parent, color, rb_reparent(left, successor), up)));
        close();
    }

    ensures plug(rb_successor_context(successor, parent, color, left, right, up), RbTree::Empty)
        == plug(up, rb_successor_splice(successor, parent, color, left, right)) by {
        apply(rb_successor_splice_cut(successor, parent, color, left, right, up, Color::Black));
        close();
    }

    ensures rb_inorder(rb_successor_splice(successor, parent, color, left, right))
        == list::append(rb_inorder(left), rb_inorder(right)) by {
        apply(rb_minimum_list(right, successor, Color::Black, RbTree::Empty));
        apply(rb_erase_two_child_splice(erased, successor, parent, color, left, right));
        reveal(rb_successor_splice(successor, parent, color, left, right));
        rewrite(rb_successor_splice(successor, parent, color, left, right), RbTree::Node(successor, parent, color, rb_reparent(left, successor), rb_reparent(rb_remove_min(right), successor)));
        close();
    }

    ensures ctx_consistent(rb_successor_context(successor, parent, color, left, right, up),
        RbTree::Empty, root_parent) == 1 by {
        apply(ctx_consistent_node_children(up, erased, parent, color, left, right, root_parent));
        apply(rb_node_is_reflexive(parent));
        apply(rb_parent_consistent_node(erased, parent, color, left, right, parent));
        apply(rb_erase_two_child_splice_parent_consistent(erased, successor, parent, color,
            left, right, parent));
        have rb_parent_consistent(rb_successor_splice(successor, parent, color, left, right), parent) == 1
            by {
            reveal(rb_successor_splice(successor, parent, color, left, right));
            rewrite(rb_successor_splice(successor, parent, color, left, right), RbTree::Node(successor, parent, color, rb_reparent(left, successor), rb_reparent(rb_remove_min(right), successor)));
            close();
        }
        apply(ctx_consistent_swap(up, erased, parent, color, left, right,
            rb_successor_splice(successor, parent, color, left, right), root_parent));
        apply(plug_parent_consistent_transport(up,
            rb_successor_splice(successor, parent, color, left, right), root_parent));
        apply(rb_successor_splice_cut(successor, parent, color, left, right, up, Color::Black));
        have rb_parent_consistent(
            plug(rb_successor_context(successor, parent, color, left, right, up), RbTree::Empty),
                root_parent) == 1 by {
            rewrite(plug(rb_successor_context(successor, parent, color, left, right, up), RbTree::Empty), plug(up, rb_successor_splice(successor, parent, color, left, right)));
            close();
        }
        apply(plug_parent_consistent_ctx(rb_successor_context(successor, parent, color, left, right, up),
            RbTree::Empty, root_parent));
        close();
    }
}

// A red leaf successor removes no black level. Its empty hole can be plugged
// immediately, and the returned whole tree needs no erase-color fixup.
theorem rb_erase_red_successor_splice(erased: struct rb_node*, successor: struct rb_node*,
        parent: struct rb_node*, color: Color, left: RbTree, right: RbTree,
        up: Context, root_parent: struct rb_node*) {
    requires rb_minimum(right) == RbMinimum::Found(successor, Color::Red, RbTree::Empty);
    requires is_rb(RbTree::Node(erased, parent, color, left, right)) == 1;
    requires ctx_rb(up, black_height(RbTree::Node(erased, parent, color, left, right)),
        rb_color(RbTree::Node(erased, parent, color, left, right))) == 1;
    requires ctx_consistent(up, RbTree::Node(erased, parent, color, left, right), root_parent) == 1;

    ensures is_rb_root(plug(up, rb_successor_splice(successor, parent, color, left, right))) == 1 by {
        apply(ctx_rb_successor_right(erased, successor, parent, color, left, right, up));
        apply(is_rb_node_right(erased, parent, color, left, right));
        apply(rb_reparent_preserves_is_rb(right, successor));
        apply(rb_minimum_reparent(right, successor));
        have rb_minimum(rb_reparent(right, successor))
            == RbMinimum::Found(successor, Color::Red, RbTree::Empty) by {
            rewrite(rb_minimum(rb_reparent(right, successor)), rb_minimum(right)); close();
        }
        have is_rb(rb_reparent(right, successor)) == 1;
        apply(rb_min_context_red_exit(rb_reparent(right, successor),
            Context::Right(successor, parent, color, rb_reparent(left, successor), up), successor));
        have ctx_rb(rb_successor_context(successor, parent, color, left, right, up),
            black_height(RbTree::Empty), rb_color(RbTree::Empty)) == 1 by {
            reveal(rb_successor_context(successor, parent, color, left, right, up));
            rewrite(rb_successor_context(successor, parent, color, left, right, up), rb_min_context(rb_reparent(right, successor), Context::Right(successor, parent, color, rb_reparent(left, successor), up)));
            reveal(black_height(RbTree::Empty));
            rewrite(black_height(RbTree::Empty), Nat::Zero()); reveal(rb_color(RbTree::Empty)); rewrite(rb_color(RbTree::Empty), Color::Black()); close();
        }
        reveal(is_rb(RbTree::Empty));
        apply(plug_rb_from_ctx_rb(rb_successor_context(successor, parent, color, left, right, up),
            RbTree::Empty));
        apply(rb_successor_splice_cut(successor, parent, color, left, right, up, Color::Red));
        rewrite(plug(up, rb_successor_splice(successor, parent, color, left, right)), plug(rb_successor_context(successor, parent, color, left, right, up), RbTree::Empty));
        close();
    }

    ensures rb_inorder(rb_successor_splice(successor, parent, color, left, right))
        == list::append(rb_inorder(left), rb_inorder(right)) by {
        apply(rb_minimum_list(right, successor, Color::Red, RbTree::Empty));
        apply(rb_erase_two_child_splice(erased, successor, parent, color, left, right));
        reveal(rb_successor_splice(successor, parent, color, left, right));
        rewrite(rb_successor_splice(successor, parent, color, left, right), RbTree::Node(successor, parent, color, rb_reparent(left, successor), rb_reparent(rb_remove_min(right), successor))); close();
    }

    ensures rb_parent_consistent(plug(up, rb_successor_splice(successor, parent, color, left, right)),
        root_parent) == 1 by {
        apply(ctx_consistent_node_children(up, erased, parent, color, left, right, root_parent));
        apply(rb_node_is_reflexive(parent));
        apply(rb_parent_consistent_node(erased, parent, color, left, right, parent));
        apply(rb_erase_two_child_splice_parent_consistent(erased, successor, parent, color,
            left, right, parent));
        have rb_parent_consistent(rb_successor_splice(successor, parent, color, left, right), parent) == 1 by {
            reveal(rb_successor_splice(successor, parent, color, left, right));
            rewrite(rb_successor_splice(successor, parent, color, left, right), RbTree::Node(successor, parent, color, rb_reparent(left, successor), rb_reparent(rb_remove_min(right), successor))); close();
        }
        apply(ctx_consistent_swap(up, erased, parent, color, left, right,
            rb_successor_splice(successor, parent, color, left, right), root_parent));
        apply(plug_parent_consistent_transport(up,
            rb_successor_splice(successor, parent, color, left, right), root_parent));
        close();
    }
}

// Exact leaf-successor replacement, retaining the erased node's parent and color.
function rb_erase_immediate_leaf_model(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) => match right {
            RbTree::Empty => RbTree::Empty,
            RbTree::Node(successor, sp, sc, sl, sr) =>
                rb_successor_splice(successor, parent, color, left, right),
        },
    }
}

function rb_erase_immediate_black_context(tree: RbTree, up: Context) -> Context {
    match tree {
        RbTree::Empty => up,
        RbTree::Node(node, parent, color, left, right) => match right {
            RbTree::Empty => up,
            RbTree::Node(successor, sp, sc, sl, sr) =>
                rb_successor_context(successor, parent, color, left, right, up),
        },
    }
}

// The parent whose child link is replaced when removing this subtree's minimum.
// Reparenting the subtree first makes the immediate case name the successor;
// every deeper minimum keeps its original parent.
function rb_min_parent(tree: RbTree) -> struct rb_node*
    decreases tree
{
    match tree {
        RbTree::Empty => 0,
        RbTree::Node(node, parent, color, left, right) => match left {
            RbTree::Empty => parent,
            RbTree::Node(a, b, c, l, r) => rb_min_parent(left),
        },
    }
}

theorem rb_min_parent_nonempty_left(node: struct rb_node*, parent: struct rb_node*,
        color: Color, left: RbTree, right: RbTree) {
    requires not(left == RbTree::Empty);
    ensures rb_min_parent(RbTree::Node(node, parent, color, left, right)) == rb_min_parent(left) by {
        let cases = induct(left);
        match left {
            RbTree::Empty => {
                have RbTree::Empty == RbTree::Empty;
                close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_min_parent(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)));
                rewrite(rb_min_parent(RbTree::Node(node, parent, color,
                    RbTree::Node(a, b, c, l, r), right)), rb_min_parent(RbTree::Node(a, b, c, l, r))); close();
            }
        }
    }
}

// Reconstruct the exact cut for both empty and nonempty replacement children.
theorem rb_min_context_cut_child(tree: RbTree, up: Context, successor: struct rb_node*,
        min_color: Color, child: RbTree) {
    requires rb_minimum(tree) == RbMinimum::Found(successor, min_color, child);
    ensures plug(rb_min_context(tree, up), rb_reparent(child, rb_min_parent(tree)))
        == plug(up, rb_remove_min(tree)) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                have not(rb_minimum(RbTree::Empty) == RbMinimum::Found(successor, min_color, child));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                if left == RbTree::Empty {
                    apply(rb_minimum_child_empty_left(node, parent, color, left, right,
                        successor, min_color, child));
                    have right == child;
                    rewrite(left, RbTree::Empty);
                    reveal(rb_min_context(RbTree::Node(node, parent, color, RbTree::Empty, right), up));
                    rewrite(rb_min_context(RbTree::Node(node, parent, color, RbTree::Empty, right), up), up);
                    reveal(rb_min_parent(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                    rewrite(rb_min_parent(RbTree::Node(node, parent, color, RbTree::Empty, right)), parent);
                    reveal(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                    rewrite(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)), rb_reparent(right, parent));
                    rewrite(right, child); close();
                } else {
                    apply(rb_minimum_nonempty_left(node, parent, color, left, right));
                    apply(ih(left, Context::Left(node, parent, color, right, up), successor, min_color, child));
                    apply(rb_remove_min_nonempty_left(node, parent, color, left, right));
                    apply(rb_min_context_nonempty_left(node, parent, color, left, right, up));
                    apply(rb_min_parent_nonempty_left(node, parent, color, left, right));
                    rewrite(rb_min_parent(RbTree::Node(node, parent, color, left, right)), rb_min_parent(left));
                    rewrite(rb_min_context(RbTree::Node(node, parent, color, left, right), up), rb_min_context(left, Context::Left(node, parent, color, right, up)));
                    rewrite(plug(rb_min_context(left, Context::Left(node, parent, color, right, up)),
                        rb_reparent(child, rb_min_parent(left))), plug(Context::Left(node, parent, color, right, up), rb_remove_min(left)));
                    reveal(plug(Context::Left(node, parent, color, right, up), rb_remove_min(left)));
                    rewrite(plug(Context::Left(node, parent, color, right, up), rb_remove_min(left)), plug(up, RbTree::Node(node, parent, color, rb_remove_min(left), right)));
                    rewrite(rb_remove_min(RbTree::Node(node, parent, color, left, right)), RbTree::Node(node, parent, color, rb_remove_min(left), right)); close();
                }
            }
        }
    }
}
