import "rbtree_model.click";

function rb_erase_root_child(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(identity, parent, color, left, right) =>
        match left {
            RbTree::Empty => right,
            RbTree::Node(child, above, child_color, child_left, child_right) => left,
        },
    }
}

theorem rb_erase_root_child_nonempty_left(node: struct rb_node*, parent: struct rb_node*, color: Color,
    left: RbTree, right: RbTree) {
    requires not(left == RbTree::Empty);
    ensures rb_erase_root_child(RbTree::Node(node, parent, color, left, right)) == left by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                have RbTree::Empty == RbTree::Empty;
                close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Node(a, b, c, l, r),
                    right)));
                rewrite(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Node(a, b, c, l, r),
                    right)), RbTree::Node(a, b, c, l, r)); close();
            }
        }
    }
}

theorem rb_erase_root_child_no_right(node: struct rb_node*, parent: struct rb_node*, color: Color, left:
    RbTree) {
    ensures rb_erase_root_child(RbTree::Node(node, parent, color, left, RbTree::Empty)) == left by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                reveal(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Empty,
                    RbTree::Empty)));
                rewrite(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Empty,
                    RbTree::Empty)), RbTree::Empty()); close();
            }
            RbTree::Node(a, b, c, l, r) => {
                reveal(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Node(a, b, c, l, r),
                    RbTree::Empty)));
                rewrite(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Node(a, b, c, l, r),
                    RbTree::Empty)), RbTree::Node(a, b, c, l, r)); close();
            }
        }
    }
}

theorem rb_erase_root_child_is_rb(tree: RbTree) {
    requires is_rb(tree) == 1;
    ensures is_rb(rb_erase_root_child(tree)) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_erase_root_child(RbTree::Empty));
                rewrite(rb_erase_root_child(RbTree::Empty), RbTree::Empty()); close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(is_rb_node_left(node, parent, color, left, right));
                apply(is_rb_node_right(node, parent, color, left, right));
                if left == RbTree::Empty {
                    rewrite(left, RbTree::Empty);
                    reveal(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                    rewrite(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Empty, right)), right);
                    close();
                } else {
                    apply(rb_erase_root_child_nonempty_left(node, parent, color, left, right));
                    rewrite(rb_erase_root_child(RbTree::Node(node, parent, color, left, right)), left);
                    close();
                }
            }
        }
    }
}

theorem rb_blacken_reparent_is_rb_root(tree: RbTree, parent: struct rb_node*) {
    requires is_rb(tree) == 1;
    ensures is_rb_root(rb_reparent(rb_recolor(tree, Color::Black), parent)) == 1 by {
        apply(is_rb_is_almost_rb_insert(tree));
        apply(rb_blacken_root_restores_rb(tree));
        apply(is_rb_root_is_rb(rb_recolor(tree, Color::Black)));
        apply(is_rb_root_root_black(rb_recolor(tree, Color::Black)));
        apply(rb_reparent_preserves_is_rb(rb_recolor(tree, Color::Black), parent));
        apply(rb_reparent_preserves_rb_root_black(rb_recolor(tree, Color::Black), parent));
        reveal(is_rb_root(rb_reparent(rb_recolor(tree, Color::Black), parent)));
        rewrite(is_rb_root(rb_reparent(rb_recolor(tree, Color::Black), parent)), ((if is_rb(rb_reparent(rb_recolor(tree, Color::Black()), parent)) == 1 { rb_root_black(rb_reparent(rb_recolor(tree, Color::Black()), parent)) } else { 0 }) as int32));
        rewrite(is_rb(rb_reparent(rb_recolor(tree, Color::Black), parent)), is_rb(rb_recolor(tree,
            Color::Black)));
        rewrite(rb_root_black(rb_reparent(rb_recolor(tree, Color::Black), parent)), rb_root_black(rb_recolor(tree, Color::Black)));
        deduce(
            is_rb(rb_recolor(tree, Color::Black)) == 1,
            rb_root_black(rb_recolor(tree, Color::Black)) == 1
        );
    }
}

theorem rb_erase_root_child_inorder(tree: RbTree) {
    requires rb_left(tree) == RbTree::Empty or rb_right(tree) == RbTree::Empty;
    ensures rb_inorder(rb_erase_root_child(tree))
    == list::append(rb_inorder(rb_left(tree)), rb_inorder(rb_right(tree))) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_erase_root_child(RbTree::Empty));
                rewrite(rb_erase_root_child(RbTree::Empty), RbTree::Empty());
                reveal(rb_left(RbTree::Empty));
                rewrite(rb_left(RbTree::Empty), RbTree::Empty()); reveal(rb_right(RbTree::Empty)); rewrite(rb_right(RbTree::Empty), RbTree::Empty());
                reveal(rb_inorder(RbTree::Empty));
                rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
                reveal(list::append(List<struct rb_node*>::Nil, List<struct rb_node*>::Nil));
                rewrite(list::append(List<struct rb_node*>::Nil, List<struct rb_node*>::Nil), List<struct rb_node*>::Nil());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_left(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_left(RbTree::Node(node, parent, color, left, right)), left);
                reveal(rb_right(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_right(RbTree::Node(node, parent, color, left, right)), right);
                cases {
                    rb_left(RbTree::Node(node, parent, color, left, right)) == RbTree::Empty => {
                        have left == RbTree::Empty;
                        rewrite(left, RbTree::Empty);
                        reveal(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Empty,
                            right)));
                        rewrite(rb_erase_root_child(RbTree::Node(node, parent, color, RbTree::Empty,
                            right)), right);
                        reveal(rb_left(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                        reveal(rb_right(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                        reveal(rb_inorder(RbTree::Empty));
                        rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
                        reveal(list::append(List::Nil, rb_inorder(right)));
                        rewrite(list::append(List::Nil, rb_inorder(right)), rb_inorder(right));
                        close();
                    }
                    rb_right(RbTree::Node(node, parent, color, left, right)) == RbTree::Empty => {
                        rewrite(right, RbTree::Empty);
                        reveal(rb_left(RbTree::Node(node, parent, color, left, RbTree::Empty)));
                        reveal(rb_right(RbTree::Node(node, parent, color, left, RbTree::Empty)));
                        reveal(rb_inorder(RbTree::Empty));
                        rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
                        apply(list::append_right_identity(rb_inorder(left)));
                        rewrite(list::append(rb_inorder(left), List::Nil), rb_inorder(left));
                        apply(rb_erase_root_child_no_right(node, parent, color, left));
                        rewrite(rb_erase_root_child(RbTree::Node(node, parent, color, left, RbTree::Empty)), left);
                        close();
                    }
                }
            }
        }
    }
}

theorem rb_erase_root_no_deficit(tree: RbTree) {
    requires is_rb(tree) == 1;
    requires rb_left(tree) == RbTree::Empty or rb_right(tree) == RbTree::Empty;
    ensures is_rb_root(rb_reparent(rb_recolor(rb_erase_root_child(tree), Color::Black), 0)) == 1 by {
        apply(rb_erase_root_child_is_rb(tree));
        apply(rb_blacken_reparent_is_rb_root(rb_erase_root_child(tree), 0));
        close();
    }
    ensures rb_inorder(rb_reparent(rb_recolor(rb_erase_root_child(tree), Color::Black), 0))
    == list::append(rb_inorder(rb_left(tree)), rb_inorder(rb_right(tree))) by {
        apply(rb_erase_root_child_inorder(tree));
        apply(rb_recolor_preserves_inorder(rb_erase_root_child(tree), Color::Black));
        apply(rb_reparent_preserves_inorder(rb_recolor(rb_erase_root_child(tree), Color::Black), 0));
        rewrite(rb_inorder(rb_reparent(rb_recolor(rb_erase_root_child(tree), Color::Black), 0)), rb_inorder(rb_recolor(rb_erase_root_child(tree), Color::Black)));
        rewrite(rb_inorder(rb_recolor(rb_erase_root_child(tree), Color::Black)), rb_inorder(rb_erase_root_child(tree)));
        close();
    }
}
