spec enum Color {
    Red,
    Black,
}

spec enum RbTree {
    Empty,
    Node(struct rb_node*, struct rb_node*, Color, RbTree, RbTree),
}

spec enum Context {
    Top,
    Left(struct rb_node*, struct rb_node*, Color, RbTree, Context),
    Right(struct rb_node*, struct rb_node*, Color, RbTree, Context),
}

function rb_inorder(tree: RbTree) -> List<struct rb_node*>
    decreases tree
{
    match tree {
        RbTree::Empty => List::Nil,
        RbTree::Node(node, parent, color, left, right) =>
            list::append(rb_inorder(left),
                List::Cons(node, rb_inorder(right))),
    }
}

function rb_member(tree: RbTree, target: struct rb_node*) -> Bool
    decreases tree
{
    match tree {
        RbTree::Empty => false,
        RbTree::Node(node, parent, color, left, right) =>
            if node == target {
                true
            } else {
                if rb_member(left, target) {
                    true
                } else {
                    rb_member(right, target)
                }
            },
    }
}

theorem rb_member_is_inorder_membership(tree: RbTree, target: struct rb_node*) {
    ensures rb_member(tree, target) == list::contains(rb_inorder(tree), target) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_member(RbTree::Empty, target));
                rewrite(rb_member(RbTree::Empty, target), false);
                reveal(rb_inorder(RbTree::Empty));
                rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
                reveal(list::contains(List::Nil, target));
                rewrite(list::contains(List::Nil, target), false);
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(ih(left, target));
                apply(ih(right, target));
                reveal(rb_member(RbTree::Node(node, parent, color, left, right), target));
                rewrite(rb_member(RbTree::Node(node, parent, color, left, right), target), (if node == target { true } else { (if rb_member(left, target) == true { true } else { rb_member(right, target) }) }));
                reveal(rb_inorder(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                apply(list::contains_append(rb_inorder(left),
                    List::Cons(node, rb_inorder(right)), target));
                rewrite(list::contains(list::append(rb_inorder(left),
                    List::Cons(node, rb_inorder(right))), target), if list::contains(rb_inorder(left), target) {
                        true
                    } else {
                        list::contains(List::Cons(node, rb_inorder(right)), target)
                    });
                apply(list::contains_cons(node, rb_inorder(right), target));
                rewrite(list::contains(List::Cons(node, rb_inorder(right)), target), if node == target {
                        true
                    } else {
                        list::contains(rb_inorder(right), target)
                    });
                rewrite(rb_member(left, target), list::contains(rb_inorder(left), target));
                rewrite(rb_member(right, target), list::contains(rb_inorder(right), target));
                if node == target {
                    have (if node == target { true } else {
                        if list::contains(rb_inorder(left), target) { true }
                        else { list::contains(rb_inorder(right), target) }
                    }) == true by close();
                    rewrite((if node == target { true } else {
                        if list::contains(rb_inorder(left), target) { true }
                        else { list::contains(rb_inorder(right), target) }
                    }), true);
                    have (if node == target { true } else { list::contains(rb_inorder(right), target) })
                        == true by close();
                    rewrite((if node == target { true } else { list::contains(rb_inorder(right), target) }), true);
                    close();
                } else {
                    have (if node == target { true } else {
                        if list::contains(rb_inorder(left), target) { true }
                        else { list::contains(rb_inorder(right), target) }
                    }) == (if list::contains(rb_inorder(left), target) { true }
                        else { list::contains(rb_inorder(right), target) }) by close();
                    rewrite((if node == target { true } else {
                        if list::contains(rb_inorder(left), target) { true }
                        else { list::contains(rb_inorder(right), target) }
                    }), (if list::contains(rb_inorder(left), target) { true }
                        else { list::contains(rb_inorder(right), target) }));
                    have (if node == target { true } else { list::contains(rb_inorder(right), target) })
                        == list::contains(rb_inorder(right), target) by close();
                    rewrite((if node == target { true } else { list::contains(rb_inorder(right), target) }),
                        list::contains(rb_inorder(right), target));
                    close();
                }
            }
        }
    }
}

function black_height(tree: RbTree) -> Nat
    decreases tree
{
    match tree {
        RbTree::Empty => Nat::Zero,
        RbTree::Node(node, parent, color, left, right) => match color {
            Color::Red => black_height(left),
            Color::Black => Nat::Succ(black_height(left)),
        },
    }
}

function rb_root_black(tree: RbTree) -> int32 {
    match tree {
        RbTree::Empty => 1,
        RbTree::Node(node, parent, color, left, right) => match color {
            Color::Red => 0,
            Color::Black => 1,
        },
    }
}

function is_rb(tree: RbTree) -> int32
    decreases tree
{
    match tree {
        RbTree::Empty => 1,
        RbTree::Node(node, parent, color, left, right) =>
            if is_rb(left) == 1 {
                if is_rb(right) == 1 {
                    if black_height(left) == black_height(right) {
                        match color {
                            Color::Red =>
                                if rb_root_black(left) == 1 {
                                    rb_root_black(right)
                                } else {
                                    0
                                },
                            Color::Black => 1,
                        }
                    } else {
                        0
                    }
                } else {
                    0
                }
            } else {
                0
            },
    }
}

function rb_left(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) => left,
    }
}

function rb_right(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) => right,
    }
}

function rb_color(tree: RbTree) -> Color {
    match tree {
        RbTree::Empty => Color::Black,
        RbTree::Node(node, parent, color, left, right) => color,
    }
}

function rb_reparent(tree: RbTree, new_parent: struct rb_node*) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) =>
            RbTree::Node(node, new_parent, color, left, right),
    }
}

theorem rb_reparent_preserves_inorder(tree: RbTree, new_parent: struct rb_node*) {
    ensures rb_inorder(rb_reparent(tree, new_parent)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent), RbTree::Node(node, new_parent, color, left, right));
                reveal(rb_inorder(RbTree::Node(node, new_parent, color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, new_parent, color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                close();
            }
        }
    }
}

theorem rb_reparent_preserves_is_rb(tree: RbTree, new_parent: struct rb_node*) {
    ensures is_rb(rb_reparent(tree, new_parent)) == is_rb(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent), RbTree::Node(node, new_parent, color, left, right));
                reveal(is_rb(RbTree::Node(node, new_parent, color, left, right)));
                rewrite(is_rb(RbTree::Node(node, new_parent, color, left, right)), ((if is_rb(left) == 1 { (if is_rb(right) == 1 { (if black_height(left) == black_height(right) { match color { Color::Red() => (if rb_root_black(left) == 1 { rb_root_black(right) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                reveal(is_rb(RbTree::Node(node, parent, color, left, right)));
                rewrite(is_rb(RbTree::Node(node, parent, color, left, right)), ((if is_rb(left) == 1 { (if is_rb(right) == 1 { (if black_height(left) == black_height(right) { match color { Color::Red() => (if rb_root_black(left) == 1 { rb_root_black(right) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                close();
            }
        }
    }
}

theorem rb_reparent_preserves_black_height(tree: RbTree, new_parent: struct rb_node*) {
    ensures black_height(rb_reparent(tree, new_parent)) == black_height(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent), RbTree::Node(node, new_parent, color, left, right));
                reveal(black_height(RbTree::Node(node, new_parent, color, left, right)));
                rewrite(black_height(RbTree::Node(node, new_parent, color, left, right)), match color { Color::Red() => black_height(left), Color::Black() => Nat::Succ(black_height(left)) });
                reveal(black_height(RbTree::Node(node, parent, color, left, right)));
                rewrite(black_height(RbTree::Node(node, parent, color, left, right)), match color { Color::Red() => black_height(left), Color::Black() => Nat::Succ(black_height(left)) });
                close();
            }
        }
    }
}

theorem rb_reparent_preserves_rb_root_black(tree: RbTree, new_parent: struct rb_node*) {
    ensures rb_root_black(rb_reparent(tree, new_parent)) == rb_root_black(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent), RbTree::Node(node, new_parent, color, left, right));
                reveal(rb_root_black(RbTree::Node(node, new_parent, color, left, right)));
                rewrite(rb_root_black(RbTree::Node(node, new_parent, color, left, right)), ((match color { Color::Red() => 0, Color::Black() => 1 }) as int32));
                reveal(rb_root_black(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_root_black(RbTree::Node(node, parent, color, left, right)), ((match color { Color::Red() => 0, Color::Black() => 1 }) as int32));
                close();
            }
        }
    }
}

function rb_rotate_left(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) => match right {
            RbTree::Empty => tree,
            RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right) =>
                RbTree::Node(pivot, parent, pivot_color,
                    RbTree::Node(node, pivot, color, left, rb_reparent(middle, node)),
                    far_right),
        },
    }
}

function rb_rotate_right(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) => match left {
            RbTree::Empty => tree,
            RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle) =>
                RbTree::Node(pivot, parent, pivot_color, far_left,
                    RbTree::Node(node, pivot, color, rb_reparent(middle, node), right)),
        },
    }
}

theorem rb_rotate_left_node_preserves_inorder(node: struct rb_node*, parent: struct rb_node*,
                                              color: Color, left: RbTree, right: RbTree) {
    ensures rb_inorder(rb_rotate_left(RbTree::Node(node, parent, color, left, right)))
        == rb_inorder(RbTree::Node(node, parent, color, left, right)) by {
        let ih = induct(right);
        match right {
            RbTree::Empty => {
                reveal(rb_rotate_left(RbTree::Node(node, parent, color, left, RbTree::Empty)));
                rewrite(rb_rotate_left(RbTree::Node(node, parent, color, left, RbTree::Empty)), RbTree::Node(node, parent, color, left, RbTree::Empty()));
                close();
            }
            RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right) => {
                reveal(rb_rotate_left(RbTree::Node(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right))));
                rewrite(rb_rotate_left(RbTree::Node(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right))), RbTree::Node(pivot, parent, pivot_color, RbTree::Node(node, pivot, color, left, rb_reparent(middle, node)), far_right));
                reveal(rb_inorder(RbTree::Node(pivot, parent, pivot_color,
                    RbTree::Node(node, pivot, color, left, rb_reparent(middle, node)),
                    far_right)));
                rewrite(rb_inorder(RbTree::Node(pivot, parent, pivot_color,
                    RbTree::Node(node, pivot, color, left, rb_reparent(middle, node)),
                    far_right)), click::list::append(rb_inorder(RbTree::Node(node, pivot, color, left, rb_reparent(middle, node))), List<struct rb_node*>::Cons(pivot, rb_inorder(far_right))));
                reveal(rb_inorder(RbTree::Node(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right))));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right))), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right)))));
                reveal(rb_inorder(RbTree::Node(node, pivot, color, left,
                    rb_reparent(middle, node))));
                rewrite(rb_inorder(RbTree::Node(node, pivot, color, left,
                    rb_reparent(middle, node))), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(rb_reparent(middle, node)))));
                reveal(rb_inorder(RbTree::Node(pivot, pivot_parent, pivot_color,
                    middle, far_right)));
                rewrite(rb_inorder(RbTree::Node(pivot, pivot_parent, pivot_color,
                    middle, far_right)), click::list::append(rb_inorder(middle), List<struct rb_node*>::Cons(pivot, rb_inorder(far_right))));
                apply(rb_reparent_preserves_inorder(middle, node));
                rewrite(rb_inorder(rb_reparent(middle, node)), rb_inorder(middle));
                apply(list::append_associative(rb_inorder(left),
                    List::Cons(node, rb_inorder(middle)),
                    List::Cons(pivot, rb_inorder(far_right))));
                rewrite(list::append(list::append(rb_inorder(left),
                    List::Cons(node, rb_inorder(middle))),
                    List::Cons(pivot, rb_inorder(far_right))), list::append(rb_inorder(left),
                        list::append(List::Cons(node, rb_inorder(middle)),
                            List::Cons(pivot, rb_inorder(far_right)))));
                reveal(list::append(List::Cons(node, rb_inorder(middle)),
                    List::Cons(pivot, rb_inorder(far_right))));
                rewrite(list::append(List::Cons(node, rb_inorder(middle)),
                    List::Cons(pivot, rb_inorder(far_right))), List<struct rb_node*>::Cons(node, click::list::append(rb_inorder(middle), List<struct rb_node*>::Cons(pivot, rb_inorder(far_right)))));
                close();
            }
        }
    }
}

theorem rb_rotate_left_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_rotate_left(tree)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_rotate_left(RbTree::Empty));
                rewrite(rb_rotate_left(RbTree::Empty), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_rotate_left_node_preserves_inorder(node, parent, color, left, right));
                close();
            }
        }
    }
}

theorem rb_rotate_right_node_preserves_inorder(node: struct rb_node*, parent: struct rb_node*,
                                               color: Color, left: RbTree, right: RbTree) {
    ensures rb_inorder(rb_rotate_right(RbTree::Node(node, parent, color, left, right)))
        == rb_inorder(RbTree::Node(node, parent, color, left, right)) by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                reveal(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                rewrite(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Empty, right)), RbTree::Node(node, parent, color, RbTree::Empty(), right));
                close();
            }
            RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle) => {
                reveal(rb_rotate_right(RbTree::Node(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right)));
                rewrite(rb_rotate_right(RbTree::Node(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right)), RbTree::Node(pivot, parent, pivot_color, far_left, RbTree::Node(node, pivot, color, rb_reparent(middle, node), right)));
                reveal(rb_inorder(RbTree::Node(pivot, parent, pivot_color, far_left,
                    RbTree::Node(node, pivot, color, rb_reparent(middle, node), right))));
                rewrite(rb_inorder(RbTree::Node(pivot, parent, pivot_color, far_left,
                    RbTree::Node(node, pivot, color, rb_reparent(middle, node), right))), click::list::append(rb_inorder(far_left), List<struct rb_node*>::Cons(pivot, rb_inorder(RbTree::Node(node, pivot, color, rb_reparent(middle, node), right)))));
                reveal(rb_inorder(RbTree::Node(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right)), click::list::append(rb_inorder(RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle)), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Node(node, pivot, color,
                    rb_reparent(middle, node), right)));
                rewrite(rb_inorder(RbTree::Node(node, pivot, color,
                    rb_reparent(middle, node), right)), click::list::append(rb_inorder(rb_reparent(middle, node)), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Node(pivot, pivot_parent, pivot_color,
                    far_left, middle)));
                rewrite(rb_inorder(RbTree::Node(pivot, pivot_parent, pivot_color,
                    far_left, middle)), click::list::append(rb_inorder(far_left), List<struct rb_node*>::Cons(pivot, rb_inorder(middle))));
                apply(rb_reparent_preserves_inorder(middle, node));
                rewrite(rb_inorder(rb_reparent(middle, node)), rb_inorder(middle));
                apply(list::append_associative(rb_inorder(far_left),
                    List::Cons(pivot, rb_inorder(middle)),
                    List::Cons(node, rb_inorder(right))));
                rewrite(list::append(list::append(rb_inorder(far_left),
                    List::Cons(pivot, rb_inorder(middle))),
                    List::Cons(node, rb_inorder(right))), list::append(rb_inorder(far_left),
                        list::append(List::Cons(pivot, rb_inorder(middle)),
                            List::Cons(node, rb_inorder(right)))));
                reveal(list::append(List::Cons(pivot, rb_inorder(middle)),
                    List::Cons(node, rb_inorder(right))));
                rewrite(list::append(List::Cons(pivot, rb_inorder(middle)),
                    List::Cons(node, rb_inorder(right))), List<struct rb_node*>::Cons(pivot, click::list::append(rb_inorder(middle), List<struct rb_node*>::Cons(node, rb_inorder(right)))));
                close();
            }
        }
    }
}

theorem rb_rotate_right_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_rotate_right(tree)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_rotate_right(RbTree::Empty));
                rewrite(rb_rotate_right(RbTree::Empty), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_rotate_right_node_preserves_inorder(node, parent, color, left, right));
                close();
            }
        }
    }
}

function rb_recolor(tree: RbTree, color: Color) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, old_color, left, right) =>
            RbTree::Node(node, parent, color, left, right),
    }
}

function rb_recolor_left(tree: RbTree, color: Color) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, old_color, left, right) =>
            RbTree::Node(node, parent, old_color, rb_recolor(left, color), right),
    }
}

function rb_recolor_right(tree: RbTree, color: Color) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, old_color, left, right) =>
            RbTree::Node(node, parent, old_color, left, rb_recolor(right, color)),
    }
}

function rb_rotate_left_at_left(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) =>
            RbTree::Node(node, parent, color, rb_rotate_left(left), right),
    }
}

function rb_rotate_right_at_right(tree: RbTree) -> RbTree {
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) =>
            RbTree::Node(node, parent, color, left, rb_rotate_right(right)),
    }
}

theorem rb_recolor_preserves_inorder(tree: RbTree, color: Color) {
    ensures rb_inorder(rb_recolor(tree, color)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor(RbTree::Empty, color));
                rewrite(rb_recolor(RbTree::Empty, color), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, old_color, left, right) => {
                reveal(rb_recolor(RbTree::Node(node, parent, old_color, left, right), color));
                rewrite(rb_recolor(RbTree::Node(node, parent, old_color, left, right), color), RbTree::Node(node, parent, color, left, right));
                reveal(rb_inorder(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Node(node, parent, old_color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, old_color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                close();
            }
        }
    }
}

theorem rb_recolor_left_preserves_inorder(tree: RbTree, color: Color) {
    ensures rb_inorder(rb_recolor_left(tree, color)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor_left(RbTree::Empty, color));
                rewrite(rb_recolor_left(RbTree::Empty, color), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, old_color, left, right) => {
                reveal(rb_recolor_left(RbTree::Node(node, parent, old_color, left, right), color));
                rewrite(rb_recolor_left(RbTree::Node(node, parent, old_color, left, right), color), RbTree::Node(node, parent, old_color, rb_recolor(left, color), right));
                reveal(rb_inorder(RbTree::Node(node, parent, old_color,
                    rb_recolor(left, color), right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, old_color,
                    rb_recolor(left, color), right)), click::list::append(rb_inorder(rb_recolor(left, color)), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Node(node, parent, old_color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, old_color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                apply(rb_recolor_preserves_inorder(left, color));
                rewrite(rb_inorder(rb_recolor(left, color)), rb_inorder(left));
                close();
            }
        }
    }
}

theorem rb_recolor_right_preserves_inorder(tree: RbTree, color: Color) {
    ensures rb_inorder(rb_recolor_right(tree, color)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor_right(RbTree::Empty, color));
                rewrite(rb_recolor_right(RbTree::Empty, color), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, old_color, left, right) => {
                reveal(rb_recolor_right(RbTree::Node(node, parent, old_color, left, right),
                    color));
                rewrite(rb_recolor_right(RbTree::Node(node, parent, old_color, left, right),
                    color), RbTree::Node(node, parent, old_color, left, rb_recolor(right, color)));
                reveal(rb_inorder(RbTree::Node(node, parent, old_color, left,
                    rb_recolor(right, color))));
                rewrite(rb_inorder(RbTree::Node(node, parent, old_color, left,
                    rb_recolor(right, color))), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(rb_recolor(right, color)))));
                reveal(rb_inorder(RbTree::Node(node, parent, old_color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, old_color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                apply(rb_recolor_preserves_inorder(right, color));
                rewrite(rb_inorder(rb_recolor(right, color)), rb_inorder(right));
                close();
            }
        }
    }
}

theorem rb_rotate_left_at_left_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_rotate_left_at_left(tree)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_rotate_left_at_left(RbTree::Empty));
                rewrite(rb_rotate_left_at_left(RbTree::Empty), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_rotate_left_at_left(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_rotate_left_at_left(RbTree::Node(node, parent, color, left, right)), RbTree::Node(node, parent, color, rb_rotate_left(left), right));
                reveal(rb_inorder(RbTree::Node(node, parent, color, rb_rotate_left(left), right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, rb_rotate_left(left), right)), click::list::append(rb_inorder(rb_rotate_left(left)), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                apply(rb_rotate_left_preserves_inorder(left));
                rewrite(rb_inorder(rb_rotate_left(left)), rb_inorder(left));
                close();
            }
        }
    }
}

theorem rb_rotate_right_at_right_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_rotate_right_at_right(tree)) == rb_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_rotate_right_at_right(RbTree::Empty));
                rewrite(rb_rotate_right_at_right(RbTree::Empty), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_rotate_right_at_right(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_rotate_right_at_right(RbTree::Node(node, parent, color, left, right)), RbTree::Node(node, parent, color, left, rb_rotate_right(right)));
                reveal(rb_inorder(RbTree::Node(node, parent, color, left,
                    rb_rotate_right(right))));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, left,
                    rb_rotate_right(right))), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(rb_rotate_right(right)))));
                reveal(rb_inorder(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                apply(rb_rotate_right_preserves_inorder(right));
                rewrite(rb_inorder(rb_rotate_right(right)), rb_inorder(right));
                close();
            }
        }
    }
}

theorem black_height_black_node(node: struct rb_node*, parent: struct rb_node*,
                                left: RbTree, right: RbTree) {
    ensures black_height(RbTree::Node(node, parent, Color::Black, left, right))
        == Nat::Succ(black_height(left)) by {
        reveal(black_height(RbTree::Node(node, parent, Color::Black, left, right)));
        rewrite(black_height(RbTree::Node(node, parent, Color::Black, left, right)), Nat::Succ(black_height(left)));
        close();
    }
}

theorem black_height_red_node(node: struct rb_node*, parent: struct rb_node*,
                              left: RbTree, right: RbTree) {
    ensures black_height(RbTree::Node(node, parent, Color::Red, left, right))
        == black_height(left) by {
        reveal(black_height(RbTree::Node(node, parent, Color::Red, left, right)));
        rewrite(black_height(RbTree::Node(node, parent, Color::Red, left, right)), black_height(left));
        close();
    }
}

theorem rb_root_black_black_node(node: struct rb_node*, parent: struct rb_node*,
                                 left: RbTree, right: RbTree) {
    ensures rb_root_black(RbTree::Node(node, parent, Color::Black, left, right)) == 1 by {
        reveal(rb_root_black(RbTree::Node(node, parent, Color::Black, left, right)));
        rewrite(rb_root_black(RbTree::Node(node, parent, Color::Black, left, right)), (1 as int32));
        close();
    }
}

theorem rb_root_black_red_node(node: struct rb_node*, parent: struct rb_node*,
                               left: RbTree, right: RbTree) {
    ensures rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)) == 0 by {
        reveal(rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)));
        rewrite(rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)), (0 as int32));
        close();
    }
}

theorem is_rb_black_node(node: struct rb_node*, parent: struct rb_node*,
                         left: RbTree, right: RbTree) {
    requires is_rb(left) == 1;
    requires is_rb(right) == 1;
    requires black_height(left) == black_height(right);

    ensures is_rb(RbTree::Node(node, parent, Color::Black, left, right)) == 1 by {
        reveal(is_rb(RbTree::Node(node, parent, Color::Black, left, right)));
        rewrite(is_rb(RbTree::Node(node, parent, Color::Black, left, right)), ((if is_rb(left) == 1 { (if is_rb(right) == 1 { (if black_height(left) == black_height(right) { match Color::Black() { Color::Red() => (if rb_root_black(left) == 1 { rb_root_black(right) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(is_rb(left), 1);
        rewrite(is_rb(right), 1);
        rewrite(black_height(left), black_height(right));
        close();
    }
}

theorem is_rb_red_node(node: struct rb_node*, parent: struct rb_node*,
                       left: RbTree, right: RbTree) {
    requires is_rb(left) == 1;
    requires is_rb(right) == 1;
    requires black_height(left) == black_height(right);
    requires rb_root_black(left) == 1;
    requires rb_root_black(right) == 1;

    ensures is_rb(RbTree::Node(node, parent, Color::Red, left, right)) == 1 by {
        reveal(is_rb(RbTree::Node(node, parent, Color::Red, left, right)));
        rewrite(is_rb(RbTree::Node(node, parent, Color::Red, left, right)), ((if is_rb(left) == 1 { (if is_rb(right) == 1 { (if black_height(left) == black_height(right) { match Color::Red() { Color::Red() => (if rb_root_black(left) == 1 { rb_root_black(right) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(rb_root_black(right), 1);
        deduce(
            is_rb(left) == 1,
            is_rb(right) == 1,
            black_height(left) == black_height(right),
            rb_root_black(left) == 1
        );
    }
}

theorem is_rb_node_left(node: struct rb_node*, parent: struct rb_node*, color: Color,
                        left: RbTree, right: RbTree) {
    requires is_rb(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures is_rb(left) == 1;
}

theorem is_rb_node_right(node: struct rb_node*, parent: struct rb_node*, color: Color,
                         left: RbTree, right: RbTree) {
    requires is_rb(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures is_rb(right) == 1;
}

theorem is_rb_node_black_heights(node: struct rb_node*, parent: struct rb_node*, color: Color,
                                 left: RbTree, right: RbTree) {
    requires is_rb(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures black_height(left) == black_height(right);
}

theorem is_rb_red_node_children_are_black(node: struct rb_node*, parent: struct rb_node*,
                                          left: RbTree, right: RbTree) {
    requires is_rb(RbTree::Node(node, parent, Color::Red, left, right)) == 1;

    ensures rb_root_black(left) == 1;
}

function is_rb_root(tree: RbTree) -> int32 {
    if is_rb(tree) == 1 {
        rb_root_black(tree)
    } else {
        0
    }
}

function almost_rb_insert(tree: RbTree) -> int32 {
    match tree {
        RbTree::Empty => 1,
        RbTree::Node(node, parent, color, left, right) =>
            if is_rb(left) == 1 {
                if is_rb(right) == 1 {
                    if black_height(left) == black_height(right) {
                        1
                    } else {
                        0
                    }
                } else {
                    0
                }
            } else {
                0
            },
    }
}

function almost_rb_erase(tree: RbTree, required: Nat) -> int32 {
    if is_rb(tree) == 1 {
        if Nat::Succ(black_height(tree)) == required {
            1
        } else {
            0
        }
    } else {
        0
    }
}

theorem almost_rb_insert_node(node: struct rb_node*, parent: struct rb_node*, color: Color,
                              left: RbTree, right: RbTree) {
    requires is_rb(left) == 1;
    requires is_rb(right) == 1;
    requires black_height(left) == black_height(right);

    ensures almost_rb_insert(RbTree::Node(node, parent, color, left, right)) == 1 by {
        reveal(almost_rb_insert(RbTree::Node(node, parent, color, left, right)));
        rewrite(almost_rb_insert(RbTree::Node(node, parent, color, left, right)), ((if is_rb(left) == 1 { (if is_rb(right) == 1 { (if black_height(left) == black_height(right) { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(is_rb(left), 1);
        rewrite(is_rb(right), 1);
        rewrite(black_height(left), black_height(right));
        close();
    }
}

theorem almost_rb_insert_node_left(node: struct rb_node*, parent: struct rb_node*, color: Color,
                                   left: RbTree, right: RbTree) {
    requires almost_rb_insert(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures is_rb(left) == 1;
}

theorem almost_rb_insert_node_right(node: struct rb_node*, parent: struct rb_node*, color: Color,
                                    left: RbTree, right: RbTree) {
    requires almost_rb_insert(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures is_rb(right) == 1;
}

theorem almost_rb_insert_node_black_heights(node: struct rb_node*, parent: struct rb_node*,
                                            color: Color, left: RbTree, right: RbTree) {
    requires almost_rb_insert(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures black_height(left) == black_height(right);
}

theorem is_rb_is_almost_rb_insert(tree: RbTree) {
    requires is_rb(tree) == 1;

    ensures almost_rb_insert(tree) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(almost_rb_insert(RbTree::Empty));
                rewrite(almost_rb_insert(RbTree::Empty), (1 as int32));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(is_rb_node_left(node, parent, color, left, right));
                apply(is_rb_node_right(node, parent, color, left, right));
                apply(is_rb_node_black_heights(node, parent, color, left, right));
                apply(almost_rb_insert_node(node, parent, color, left, right));
                close();
            }
        }
    }
}

theorem almost_rb_insert_black_root_is_rb(node: struct rb_node*, parent: struct rb_node*,
                                          left: RbTree, right: RbTree) {
    requires almost_rb_insert(RbTree::Node(node, parent, Color::Black, left, right)) == 1;

    ensures is_rb(RbTree::Node(node, parent, Color::Black, left, right)) == 1 by {
        apply(almost_rb_insert_node_left(node, parent, Color::Black, left, right));
        apply(almost_rb_insert_node_right(node, parent, Color::Black, left, right));
        apply(almost_rb_insert_node_black_heights(node, parent, Color::Black, left, right));
        apply(is_rb_black_node(node, parent, left, right));
        close();
    }
}

theorem rb_blacken_root_restores_rb(tree: RbTree) {
    requires almost_rb_insert(tree) == 1;

    ensures is_rb_root(rb_recolor(tree, Color::Black)) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor(RbTree::Empty, Color::Black));
                rewrite(rb_recolor(RbTree::Empty, Color::Black), RbTree::Empty());
                reveal(is_rb_root(RbTree::Empty));
                rewrite(is_rb_root(RbTree::Empty), ((if is_rb(RbTree::Empty()) == 1 { rb_root_black(RbTree::Empty()) } else { 0 }) as int32));
                reveal(is_rb(RbTree::Empty));
                rewrite(is_rb(RbTree::Empty), (1 as int32));
                reveal(rb_root_black(RbTree::Empty));
                rewrite(rb_root_black(RbTree::Empty), (1 as int32));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(almost_rb_insert_node_left(node, parent, color, left, right));
                apply(almost_rb_insert_node_right(node, parent, color, left, right));
                apply(almost_rb_insert_node_black_heights(node, parent, color, left, right));
                apply(is_rb_black_node(node, parent, left, right));
                apply(rb_root_black_black_node(node, parent, left, right));
                reveal(rb_recolor(RbTree::Node(node, parent, color, left, right), Color::Black));
                rewrite(rb_recolor(RbTree::Node(node, parent, color, left, right), Color::Black), RbTree::Node(node, parent, Color::Black(), left, right));
                reveal(is_rb_root(RbTree::Node(node, parent, Color::Black, left, right)));
                rewrite(is_rb_root(RbTree::Node(node, parent, Color::Black, left, right)), ((if is_rb(RbTree::Node(node, parent, Color::Black(), left, right)) == 1 { rb_root_black(RbTree::Node(node, parent, Color::Black(), left, right)) } else { 0 }) as int32));
                rewrite(rb_root_black(RbTree::Node(node, parent, Color::Black, left, right)), 1);
                close();
            }
        }
    }
}

theorem almost_rb_erase_node(tree: RbTree, required: Nat) {
    requires is_rb(tree) == 1;
    requires Nat::Succ(black_height(tree)) == required;

    ensures almost_rb_erase(tree, required) == 1 by {
        reveal(almost_rb_erase(tree, required));
        rewrite(almost_rb_erase(tree, required), ((if is_rb(tree) == 1 { (if Nat::Succ(black_height(tree)) == required { 1 } else { 0 }) } else { 0 }) as int32));
        rewrite(is_rb(tree), 1);
        rewrite(Nat::Succ(black_height(tree)), required);
        close();
    }
}

theorem almost_rb_erase_is_rb(tree: RbTree, required: Nat) {
    requires almost_rb_erase(tree, required) == 1;

    ensures is_rb(tree) == 1;
}

theorem almost_rb_erase_black_deficit(tree: RbTree, required: Nat) {
    requires almost_rb_erase(tree, required) == 1;

    ensures Nat::Succ(black_height(tree)) == required;
}

function rb_insert_fix_recolor(tree: RbTree) -> RbTree {
    rb_recolor(rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black), Color::Red)
}

function rb_insert_fix_inner_left(tree: RbTree) -> RbTree {
    rb_rotate_left_at_left(tree)
}

function rb_insert_fix_inner_right(tree: RbTree) -> RbTree {
    rb_rotate_right_at_right(tree)
}

function rb_insert_fix_outer_left(tree: RbTree) -> RbTree {
    rb_recolor(rb_recolor_right(rb_rotate_right(tree), Color::Red), Color::Black)
}

function rb_insert_fix_outer_right(tree: RbTree) -> RbTree {
    rb_recolor(rb_recolor_left(rb_rotate_left(tree), Color::Red), Color::Black)
}


theorem rb_insert_fix_recolor_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_insert_fix_recolor(tree)) == rb_inorder(tree) by {
        reveal(rb_insert_fix_recolor(tree));
        rewrite(rb_insert_fix_recolor(tree), rb_recolor(rb_recolor_left(rb_recolor_right(tree, Color::Black()), Color::Black()), Color::Red()));
        apply(rb_recolor_preserves_inorder(
            rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black), Color::Red));
        rewrite(rb_inorder(rb_recolor(
            rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black), Color::Red)), rb_inorder(rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black)));
        apply(rb_recolor_left_preserves_inorder(
            rb_recolor_right(tree, Color::Black), Color::Black));
        rewrite(rb_inorder(rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black)), rb_inorder(rb_recolor_right(tree, Color::Black)));
        apply(rb_recolor_right_preserves_inorder(tree, Color::Black));
        close();
    }
}

theorem rb_insert_fix_inner_left_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_insert_fix_inner_left(tree)) == rb_inorder(tree) by {
        reveal(rb_insert_fix_inner_left(tree));
        rewrite(rb_insert_fix_inner_left(tree), rb_rotate_left_at_left(tree));
        apply(rb_rotate_left_at_left_preserves_inorder(tree));
        close();
    }
}

theorem rb_insert_fix_inner_right_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_insert_fix_inner_right(tree)) == rb_inorder(tree) by {
        reveal(rb_insert_fix_inner_right(tree));
        rewrite(rb_insert_fix_inner_right(tree), rb_rotate_right_at_right(tree));
        apply(rb_rotate_right_at_right_preserves_inorder(tree));
        close();
    }
}

theorem rb_insert_fix_outer_left_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_insert_fix_outer_left(tree)) == rb_inorder(tree) by {
        reveal(rb_insert_fix_outer_left(tree));
        rewrite(rb_insert_fix_outer_left(tree), rb_recolor(rb_recolor_right(rb_rotate_right(tree), Color::Red()), Color::Black()));
        apply(rb_recolor_preserves_inorder(
            rb_recolor_right(rb_rotate_right(tree), Color::Red), Color::Black));
        rewrite(rb_inorder(rb_recolor(
            rb_recolor_right(rb_rotate_right(tree), Color::Red), Color::Black)), rb_inorder(rb_recolor_right(rb_rotate_right(tree), Color::Red)));
        apply(rb_recolor_right_preserves_inorder(rb_rotate_right(tree), Color::Red));
        rewrite(rb_inorder(rb_recolor_right(rb_rotate_right(tree), Color::Red)), rb_inorder(rb_rotate_right(tree)));
        apply(rb_rotate_right_preserves_inorder(tree));
        close();
    }
}

theorem rb_insert_fix_outer_right_preserves_inorder(tree: RbTree) {
    ensures rb_inorder(rb_insert_fix_outer_right(tree)) == rb_inorder(tree) by {
        reveal(rb_insert_fix_outer_right(tree));
        rewrite(rb_insert_fix_outer_right(tree), rb_recolor(rb_recolor_left(rb_rotate_left(tree), Color::Red()), Color::Black()));
        apply(rb_recolor_preserves_inorder(
            rb_recolor_left(rb_rotate_left(tree), Color::Red), Color::Black));
        rewrite(rb_inorder(rb_recolor(
            rb_recolor_left(rb_rotate_left(tree), Color::Red), Color::Black)), rb_inorder(rb_recolor_left(rb_rotate_left(tree), Color::Red)));
        apply(rb_recolor_left_preserves_inorder(rb_rotate_left(tree), Color::Red));
        rewrite(rb_inorder(rb_recolor_left(rb_rotate_left(tree), Color::Red)), rb_inorder(rb_rotate_left(tree)));
        apply(rb_rotate_left_preserves_inorder(tree));
        close();
    }
}

theorem rb_insert_fix_recolor_propagates(grandparent: struct rb_node*,
                                         above: struct rb_node*,
                                         parent: struct rb_node*,
                                         uncle: struct rb_node*,
                                         a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    requires is_rb(a) == 1;
    requires is_rb(b) == 1;
    requires is_rb(c) == 1;
    requires is_rb(d) == 1;
    requires black_height(a) == black_height(b);
    requires black_height(b) == black_height(c);
    requires black_height(c) == black_height(d);

    ensures almost_rb_insert(rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red, a, b),
            RbTree::Node(uncle, grandparent, Color::Red, c, d)))) == 1 by {
        reveal(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        rewrite(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))), rb_recolor(rb_recolor_left(rb_recolor_right(RbTree::Node(grandparent, above, Color::Black(), RbTree::Node(parent, grandparent, Color::Red(), a, b), RbTree::Node(uncle, grandparent, Color::Red(), c, d)), Color::Black()), Color::Black()), Color::Red()));
        reveal(rb_recolor_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d)), Color::Black));
        rewrite(rb_recolor_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d)), Color::Black), RbTree::Node(grandparent, above, Color::Black(), RbTree::Node(parent, grandparent, Color::Red(), a, b), rb_recolor(RbTree::Node(uncle, grandparent, Color::Red(), c, d), Color::Black())));
        reveal(rb_recolor(RbTree::Node(uncle, grandparent, Color::Red, c, d), Color::Black));
        rewrite(rb_recolor(RbTree::Node(uncle, grandparent, Color::Red, c, d), Color::Black), RbTree::Node(uncle, grandparent, Color::Black(), c, d));
        reveal(rb_recolor_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), Color::Black));
        rewrite(rb_recolor_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), Color::Black), RbTree::Node(grandparent, above, Color::Black(), rb_recolor(RbTree::Node(parent, grandparent, Color::Red(), a, b), Color::Black()), RbTree::Node(uncle, grandparent, Color::Black(), c, d)));
        reveal(rb_recolor(RbTree::Node(parent, grandparent, Color::Red, a, b), Color::Black));
        rewrite(rb_recolor(RbTree::Node(parent, grandparent, Color::Red, a, b), Color::Black), RbTree::Node(parent, grandparent, Color::Black(), a, b));
        reveal(rb_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), Color::Red));
        rewrite(rb_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), Color::Red), RbTree::Node(grandparent, above, Color::Red(), RbTree::Node(parent, grandparent, Color::Black(), a, b), RbTree::Node(uncle, grandparent, Color::Black(), c, d)));
        apply(is_rb_black_node(parent, grandparent, a, b));
        apply(is_rb_black_node(uncle, grandparent, c, d));
        apply(black_height_black_node(parent, grandparent, a, b));
        apply(black_height_black_node(uncle, grandparent, c, d));
        have black_height(RbTree::Node(parent, grandparent, Color::Black, a, b))
            == black_height(RbTree::Node(uncle, grandparent, Color::Black, c, d)) by {
            rewrite(black_height(RbTree::Node(parent, grandparent, Color::Black, a, b)), Nat::Succ(black_height(a)));
            rewrite(black_height(RbTree::Node(uncle, grandparent, Color::Black, c, d)), Nat::Succ(black_height(c)));
            rewrite(black_height(a), black_height(b));
            rewrite(black_height(b), black_height(c));
            close();
        }
        apply(almost_rb_insert_node(grandparent, above, Color::Red,
            RbTree::Node(parent, grandparent, Color::Black, a, b),
            RbTree::Node(uncle, grandparent, Color::Black, c, d)));
        close();
    }
}

theorem rb_insert_fix_outer_left_restores(grandparent: struct rb_node*,
                                          above: struct rb_node*,
                                          parent: struct rb_node*,
                                          cursor: struct rb_node*,
                                          a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    requires is_rb(a) == 1;
    requires is_rb(b) == 1;
    requires is_rb(c) == 1;
    requires is_rb(d) == 1;
    requires rb_root_black(a) == 1;
    requires rb_root_black(b) == 1;
    requires rb_root_black(c) == 1;
    requires rb_root_black(d) == 1;
    requires black_height(a) == black_height(b);
    requires black_height(b) == black_height(c);
    requires black_height(c) == black_height(d);

    ensures is_rb(rb_insert_fix_outer_left(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b), c),
            d))) == 1 by {
        reveal(rb_insert_fix_outer_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)));
        rewrite(rb_insert_fix_outer_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)), rb_recolor(rb_recolor_right(rb_rotate_right(RbTree::Node(grandparent, above, Color::Black(), RbTree::Node(parent, grandparent, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), a, b), c), d)), Color::Red()), Color::Black()));
        reveal(rb_rotate_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)));
        rewrite(rb_rotate_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)), RbTree::Node(parent, above, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), a, b), RbTree::Node(grandparent, parent, Color::Black(), rb_reparent(c, grandparent), d)));
        reveal(rb_recolor_right(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Black,
                    rb_reparent(c, grandparent), d)), Color::Red));
        rewrite(rb_recolor_right(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Black,
                    rb_reparent(c, grandparent), d)), Color::Red), RbTree::Node(parent, above, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), a, b), rb_recolor(RbTree::Node(grandparent, parent, Color::Black(), rb_reparent(c, grandparent), d), Color::Red())));
        reveal(rb_recolor(RbTree::Node(grandparent, parent, Color::Black,
            rb_reparent(c, grandparent), d), Color::Red));
        rewrite(rb_recolor(RbTree::Node(grandparent, parent, Color::Black,
            rb_reparent(c, grandparent), d), Color::Red), RbTree::Node(grandparent, parent, Color::Red(), rb_reparent(c, grandparent), d));
        reveal(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Red,
                    rb_reparent(c, grandparent), d)), Color::Black));
        rewrite(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Red,
                    rb_reparent(c, grandparent), d)), Color::Black), RbTree::Node(parent, above, Color::Black(), RbTree::Node(cursor, parent, Color::Red(), a, b), RbTree::Node(grandparent, parent, Color::Red(), rb_reparent(c, grandparent), d)));
        apply(rb_reparent_preserves_is_rb(c, grandparent));
        apply(rb_reparent_preserves_black_height(c, grandparent));
        apply(rb_reparent_preserves_rb_root_black(c, grandparent));
        apply(is_rb_red_node(cursor, parent, a, b));
        have is_rb(rb_reparent(c, grandparent)) == 1;
        have black_height(rb_reparent(c, grandparent)) == black_height(d);
        have rb_root_black(rb_reparent(c, grandparent)) == 1;
        apply(is_rb_red_node(grandparent, parent, rb_reparent(c, grandparent), d));
        apply(black_height_red_node(cursor, parent, a, b));
        apply(black_height_red_node(grandparent, parent, rb_reparent(c, grandparent), d));
        have black_height(RbTree::Node(cursor, parent, Color::Red, a, b))
            == black_height(RbTree::Node(grandparent, parent, Color::Red,
                rb_reparent(c, grandparent), d)) by {
            rewrite(black_height(RbTree::Node(cursor, parent, Color::Red, a, b)), black_height(a));
            rewrite(black_height(RbTree::Node(grandparent, parent, Color::Red,
                rb_reparent(c, grandparent), d)), black_height(rb_reparent(c, grandparent)));
            rewrite(black_height(rb_reparent(c, grandparent)), black_height(c));
            rewrite(black_height(a), black_height(b));
            rewrite(black_height(b), black_height(c));
            close();
        }
        apply(is_rb_black_node(parent, above,
            RbTree::Node(cursor, parent, Color::Red, a, b),
            RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d)));
        close();
    }
}

theorem rb_insert_fix_outer_right_restores(grandparent: struct rb_node*,
                                           above: struct rb_node*,
                                           parent: struct rb_node*,
                                           cursor: struct rb_node*,
                                           a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    requires is_rb(a) == 1;
    requires is_rb(b) == 1;
    requires is_rb(c) == 1;
    requires is_rb(d) == 1;
    requires rb_root_black(a) == 1;
    requires rb_root_black(b) == 1;
    requires rb_root_black(c) == 1;
    requires rb_root_black(d) == 1;
    requires black_height(a) == black_height(b);
    requires black_height(b) == black_height(c);
    requires black_height(c) == black_height(d);

    ensures is_rb(rb_insert_fix_outer_right(
        RbTree::Node(grandparent, above, Color::Black, a,
            RbTree::Node(parent, grandparent, Color::Red, b,
                RbTree::Node(cursor, parent, Color::Red, c, d))))) == 1 by {
        reveal(rb_insert_fix_outer_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))));
        rewrite(rb_insert_fix_outer_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))), rb_recolor(rb_recolor_left(rb_rotate_left(RbTree::Node(grandparent, above, Color::Black(), a, RbTree::Node(parent, grandparent, Color::Red(), b, RbTree::Node(cursor, parent, Color::Red(), c, d)))), Color::Red()), Color::Black()));
        reveal(rb_rotate_left(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))));
        rewrite(rb_rotate_left(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))), RbTree::Node(parent, above, Color::Red(), RbTree::Node(grandparent, parent, Color::Black(), a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red(), c, d)));
        reveal(rb_recolor_left(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Black, a,
                    rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Red));
        rewrite(rb_recolor_left(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Black, a,
                    rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Red), RbTree::Node(parent, above, Color::Red(), rb_recolor(RbTree::Node(grandparent, parent, Color::Black(), a, rb_reparent(b, grandparent)), Color::Red()), RbTree::Node(cursor, parent, Color::Red(), c, d)));
        reveal(rb_recolor(RbTree::Node(grandparent, parent, Color::Black, a,
            rb_reparent(b, grandparent)), Color::Red));
        rewrite(rb_recolor(RbTree::Node(grandparent, parent, Color::Black, a,
            rb_reparent(b, grandparent)), Color::Red), RbTree::Node(grandparent, parent, Color::Red(), a, rb_reparent(b, grandparent)));
        reveal(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Black));
        rewrite(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Black), RbTree::Node(parent, above, Color::Black(), RbTree::Node(grandparent, parent, Color::Red(), a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red(), c, d)));
        apply(rb_reparent_preserves_is_rb(b, grandparent));
        apply(rb_reparent_preserves_black_height(b, grandparent));
        apply(rb_reparent_preserves_rb_root_black(b, grandparent));
        have is_rb(rb_reparent(b, grandparent)) == 1;
        have black_height(a) == black_height(rb_reparent(b, grandparent));
        have rb_root_black(rb_reparent(b, grandparent)) == 1;
        apply(is_rb_red_node(grandparent, parent, a, rb_reparent(b, grandparent)));
        apply(is_rb_red_node(cursor, parent, c, d));
        apply(black_height_red_node(grandparent, parent, a, rb_reparent(b, grandparent)));
        apply(black_height_red_node(cursor, parent, c, d));
        have black_height(RbTree::Node(grandparent, parent, Color::Red, a,
                rb_reparent(b, grandparent)))
            == black_height(RbTree::Node(cursor, parent, Color::Red, c, d)) by {
            rewrite(black_height(RbTree::Node(grandparent, parent, Color::Red, a,
                rb_reparent(b, grandparent))), black_height(a));
            rewrite(black_height(RbTree::Node(cursor, parent, Color::Red, c, d)), black_height(c));
            rewrite(black_height(a), black_height(b));
            rewrite(black_height(b), black_height(c));
            close();
        }
        apply(is_rb_black_node(parent, above,
            RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)),
            RbTree::Node(cursor, parent, Color::Red, c, d)));
        close();
    }
}

theorem rb_insert_fix_inner_left_becomes_outer(grandparent: struct rb_node*,
                                               above: struct rb_node*,
                                               parent: struct rb_node*,
                                               cursor: struct rb_node*,
                                               a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    ensures rb_insert_fix_inner_left(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red, a,
                RbTree::Node(cursor, parent, Color::Red, b, c)),
            d))
        == RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(cursor, grandparent, Color::Red,
                RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), c),
            d) by {
        reveal(rb_insert_fix_inner_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a,
                    RbTree::Node(cursor, parent, Color::Red, b, c)),
                d)));
        rewrite(rb_insert_fix_inner_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a,
                    RbTree::Node(cursor, parent, Color::Red, b, c)),
                d)), rb_rotate_left_at_left(RbTree::Node(grandparent, above, Color::Black(), RbTree::Node(parent, grandparent, Color::Red(), a, RbTree::Node(cursor, parent, Color::Red(), b, c)), d)));
        reveal(rb_rotate_left_at_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a,
                    RbTree::Node(cursor, parent, Color::Red, b, c)),
                d)));
        rewrite(rb_rotate_left_at_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a,
                    RbTree::Node(cursor, parent, Color::Red, b, c)),
                d)), RbTree::Node(grandparent, above, Color::Black(), rb_rotate_left(RbTree::Node(parent, grandparent, Color::Red(), a, RbTree::Node(cursor, parent, Color::Red(), b, c))), d));
        reveal(rb_rotate_left(
            RbTree::Node(parent, grandparent, Color::Red, a,
                RbTree::Node(cursor, parent, Color::Red, b, c))));
        rewrite(rb_rotate_left(
            RbTree::Node(parent, grandparent, Color::Red, a,
                RbTree::Node(cursor, parent, Color::Red, b, c))), RbTree::Node(cursor, grandparent, Color::Red(), RbTree::Node(parent, cursor, Color::Red(), a, rb_reparent(b, parent)), c));
        close();
    }
}

theorem rb_insert_fix_inner_right_becomes_outer(grandparent: struct rb_node*,
                                                above: struct rb_node*,
                                                parent: struct rb_node*,
                                                cursor: struct rb_node*,
                                                a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    ensures rb_insert_fix_inner_right(
        RbTree::Node(grandparent, above, Color::Black, a,
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, b, c), d)))
        == RbTree::Node(grandparent, above, Color::Black, a,
            RbTree::Node(cursor, grandparent, Color::Red, b,
                RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))) by {
        reveal(rb_insert_fix_inner_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, b, c), d))));
        rewrite(rb_insert_fix_inner_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, b, c), d))), rb_rotate_right_at_right(RbTree::Node(grandparent, above, Color::Black(), a, RbTree::Node(parent, grandparent, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), b, c), d))));
        reveal(rb_rotate_right_at_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, b, c), d))));
        rewrite(rb_rotate_right_at_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, b, c), d))), RbTree::Node(grandparent, above, Color::Black(), a, rb_rotate_right(RbTree::Node(parent, grandparent, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), b, c), d))));
        reveal(rb_rotate_right(
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, b, c), d)));
        rewrite(rb_rotate_right(
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, b, c), d)), RbTree::Node(cursor, grandparent, Color::Red(), b, RbTree::Node(parent, cursor, Color::Red(), rb_reparent(c, parent), d)));
        close();
    }
}

theorem rb_insert_fix_inner_left_restores(grandparent: struct rb_node*,
                                          above: struct rb_node*,
                                          parent: struct rb_node*,
                                          cursor: struct rb_node*,
                                          a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    requires is_rb(a) == 1;
    requires is_rb(b) == 1;
    requires is_rb(c) == 1;
    requires is_rb(d) == 1;
    requires rb_root_black(a) == 1;
    requires rb_root_black(b) == 1;
    requires rb_root_black(c) == 1;
    requires rb_root_black(d) == 1;
    requires black_height(a) == black_height(b);
    requires black_height(b) == black_height(c);
    requires black_height(c) == black_height(d);

    ensures is_rb(rb_insert_fix_outer_left(rb_insert_fix_inner_left(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red, a,
                RbTree::Node(cursor, parent, Color::Red, b, c)),
            d)))) == 1 by {
        apply(rb_insert_fix_inner_left_becomes_outer(grandparent, above, parent, cursor,
            a, b, c, d));
        rewrite(rb_insert_fix_inner_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a,
                    RbTree::Node(cursor, parent, Color::Red, b, c)),
                d)), RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(cursor, grandparent, Color::Red,
                    RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), c),
                d));
        apply(rb_reparent_preserves_is_rb(b, parent));
        apply(rb_reparent_preserves_black_height(b, parent));
        apply(rb_reparent_preserves_rb_root_black(b, parent));
        have is_rb(rb_reparent(b, parent)) == 1;
        have rb_root_black(rb_reparent(b, parent)) == 1;
        have black_height(a) == black_height(rb_reparent(b, parent));
        have black_height(rb_reparent(b, parent)) == black_height(c);
        apply(rb_insert_fix_outer_left_restores(grandparent, above, cursor, parent,
            a, rb_reparent(b, parent), c, d));
        close();
    }
}

theorem rb_insert_fix_inner_right_restores(grandparent: struct rb_node*,
                                           above: struct rb_node*,
                                           parent: struct rb_node*,
                                           cursor: struct rb_node*,
                                           a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    requires is_rb(a) == 1;
    requires is_rb(b) == 1;
    requires is_rb(c) == 1;
    requires is_rb(d) == 1;
    requires rb_root_black(a) == 1;
    requires rb_root_black(b) == 1;
    requires rb_root_black(c) == 1;
    requires rb_root_black(d) == 1;
    requires black_height(a) == black_height(b);
    requires black_height(b) == black_height(c);
    requires black_height(c) == black_height(d);

    ensures is_rb(rb_insert_fix_outer_right(rb_insert_fix_inner_right(
        RbTree::Node(grandparent, above, Color::Black, a,
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, b, c), d))))) == 1 by {
        apply(rb_insert_fix_inner_right_becomes_outer(grandparent, above, parent, cursor,
            a, b, c, d));
        rewrite(rb_insert_fix_inner_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, b, c), d))), RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(cursor, grandparent, Color::Red, b,
                    RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))));
        apply(rb_reparent_preserves_is_rb(c, parent));
        apply(rb_reparent_preserves_black_height(c, parent));
        apply(rb_reparent_preserves_rb_root_black(c, parent));
        have is_rb(rb_reparent(c, parent)) == 1;
        have rb_root_black(rb_reparent(c, parent)) == 1;
        have black_height(b) == black_height(rb_reparent(c, parent));
        have black_height(rb_reparent(c, parent)) == black_height(d);
        apply(rb_insert_fix_outer_right_restores(grandparent, above, cursor, parent,
            a, b, rb_reparent(c, parent), d));
        close();
    }
}

function list_tail<T>(xs: List<T>) -> List<T> {
    match xs {
        List::Nil => List::Nil,
        List::Cons(head, tail) => tail,
    }
}

theorem list_tail_cons<T>(head: T, tail: List<T>) {
    ensures list_tail(List::Cons(head, tail)) == tail by {
        reveal(list_tail(List::Cons(head, tail)));
        rewrite(list_tail(List::Cons(head, tail)), tail);
        close();
    }
}

function rb_min_list(tree: RbTree) -> List<struct rb_node*>
    decreases tree
{
    match tree {
        RbTree::Empty => List::Nil,
        RbTree::Node(node, parent, color, left, right) => match left {
            RbTree::Empty => List::Cons(node, List::Nil),
            RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right) =>
                rb_min_list(left),
        },
    }
}

function rb_remove_min(tree: RbTree) -> RbTree
    decreases tree
{
    match tree {
        RbTree::Empty => RbTree::Empty,
        RbTree::Node(node, parent, color, left, right) => match left {
            RbTree::Empty => rb_reparent(right, parent),
            RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right) =>
                RbTree::Node(node, parent, color, rb_remove_min(left), right),
        },
    }
}

theorem rb_inorder_node_splits(node: struct rb_node*, parent: struct rb_node*, color: Color,
                               left: RbTree, right: RbTree) {
    ensures rb_inorder(RbTree::Node(node, parent, color, left, right))
        == list::append(rb_inorder(left),
            List::Cons(node, rb_inorder(right))) by {
        reveal(rb_inorder(RbTree::Node(node, parent, color, left, right)));
        rewrite(rb_inorder(RbTree::Node(node, parent, color, left, right)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(node, rb_inorder(right))));
        close();
    }
}

theorem rb_erase_no_left_child(erased: struct rb_node*, parent: struct rb_node*, color: Color,
                               right: RbTree) {
    ensures rb_inorder(RbTree::Node(erased, parent, color, RbTree::Empty, right))
        == List::Cons(erased, rb_inorder(right)) by {
        reveal(rb_inorder(RbTree::Node(erased, parent, color, RbTree::Empty, right)));
        rewrite(rb_inorder(RbTree::Node(erased, parent, color, RbTree::Empty, right)), click::list::append(rb_inorder(RbTree::Empty()), List<struct rb_node*>::Cons(erased, rb_inorder(right))));
        reveal(rb_inorder(RbTree::Empty));
        rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
        reveal(list::append(List::Nil,
            List::Cons(erased, rb_inorder(right))));
        rewrite(list::append(List::Nil,
            List::Cons(erased, rb_inorder(right))), List<struct rb_node*>::Cons(erased, rb_inorder(right)));
        close();
    }
}

theorem rb_erase_no_right_child(erased: struct rb_node*, parent: struct rb_node*, color: Color,
                                left: RbTree) {
    ensures rb_inorder(RbTree::Node(erased, parent, color, left, RbTree::Empty))
        == list::append(rb_inorder(left),
            List::Cons(erased, List::Nil)) by {
        reveal(rb_inorder(RbTree::Node(erased, parent, color, left, RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(erased, parent, color, left, RbTree::Empty)), click::list::append(rb_inorder(left), List<struct rb_node*>::Cons(erased, rb_inorder(RbTree::Empty()))));
        reveal(rb_inorder(RbTree::Empty));
        rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
        close();
    }
}

theorem rb_min_list_splits_node(node: struct rb_node*, parent: struct rb_node*, color: Color,
                                left: RbTree, right: RbTree) {
    requires rb_inorder(left)
        == list::append(rb_min_list(left), rb_inorder(rb_remove_min(left)));

    ensures rb_inorder(RbTree::Node(node, parent, color, left, right))
        == list::append(rb_min_list(RbTree::Node(node, parent, color, left, right)),
            rb_inorder(rb_remove_min(RbTree::Node(node, parent, color, left, right)))) by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                reveal(rb_min_list(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                rewrite(rb_min_list(RbTree::Node(node, parent, color, RbTree::Empty, right)), List<struct rb_node*>::Cons(node, List<struct rb_node*>::Nil()));
                reveal(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                rewrite(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)), rb_reparent(right, parent));
                apply(rb_reparent_preserves_inorder(right, parent));
                rewrite(rb_inorder(rb_reparent(right, parent)), rb_inorder(right));
                reveal(rb_inorder(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color, RbTree::Empty, right)), click::list::append(rb_inorder(RbTree::Empty()), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Empty));
                rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
                reveal(list::append(List::Nil,
                    List::Cons(node, rb_inorder(right))));
                rewrite(list::append(List::Nil,
                    List::Cons(node, rb_inorder(right))), List<struct rb_node*>::Cons(node, rb_inorder(right)));
                reveal(list::append(List::Cons(node,
                    List::Nil), rb_inorder(right)));
                rewrite(list::append(List::Cons(node,
                    List::Nil), rb_inorder(right)), List<struct rb_node*>::Cons(node, click::list::append(List<struct rb_node*>::Nil(), rb_inorder(right))));
                reveal(list::append(List::Nil, rb_inorder(right)));
                rewrite(list::append(List::Nil, rb_inorder(right)), rb_inorder(right));
                close();
            }
            RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right) => {
                reveal(rb_min_list(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)));
                rewrite(rb_min_list(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)), rb_min_list(RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right)));
                reveal(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)));
                rewrite(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)), RbTree::Node(node, parent, color, rb_remove_min(RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right)), right));
                reveal(rb_inorder(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)), click::list::append(rb_inorder(RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right)), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                reveal(rb_inorder(RbTree::Node(node, parent, color,
                    rb_remove_min(RbTree::Node(inner_node, inner_parent, inner_color,
                        inner_left, inner_right)),
                    right)));
                rewrite(rb_inorder(RbTree::Node(node, parent, color,
                    rb_remove_min(RbTree::Node(inner_node, inner_parent, inner_color,
                        inner_left, inner_right)),
                    right)), click::list::append(rb_inorder(rb_remove_min(RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right))), List<struct rb_node*>::Cons(node, rb_inorder(right))));
                rewrite(rb_inorder(RbTree::Node(inner_node, inner_parent, inner_color,
                        inner_left, inner_right)), list::append(
                        rb_min_list(RbTree::Node(inner_node, inner_parent, inner_color,
                            inner_left, inner_right)),
                        rb_inorder(rb_remove_min(
                            RbTree::Node(inner_node, inner_parent, inner_color,
                                inner_left, inner_right)))));
                apply(list::append_associative(
                    rb_min_list(RbTree::Node(inner_node, inner_parent, inner_color,
                        inner_left, inner_right)),
                    rb_inorder(rb_remove_min(
                        RbTree::Node(inner_node, inner_parent, inner_color,
                            inner_left, inner_right))),
                    List::Cons(node, rb_inorder(right))));
                close();
            }
        }
    }
}

theorem rb_min_list_splits_inorder(tree: RbTree) {
    ensures rb_inorder(tree)
        == list::append(rb_min_list(tree), rb_inorder(rb_remove_min(tree))) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_min_list(RbTree::Empty));
                rewrite(rb_min_list(RbTree::Empty), List<struct rb_node*>::Nil());
                reveal(rb_remove_min(RbTree::Empty));
                rewrite(rb_remove_min(RbTree::Empty), RbTree::Empty());
                reveal(rb_inorder(RbTree::Empty));
                rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
                reveal(list::append(List<struct rb_node*>::Nil, List<struct rb_node*>::Nil));
                rewrite(list::append(List<struct rb_node*>::Nil, List<struct rb_node*>::Nil), List<struct rb_node*>::Nil());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(ih(left));
                apply(rb_min_list_splits_node(node, parent, color, left, right));
                close();
            }
        }
    }
}

theorem rb_remove_min_drops_head(tree: RbTree, minimum: struct rb_node*) {
    requires rb_min_list(tree)
        == List::Cons(minimum, List::Nil);

    ensures rb_inorder(tree)
        == List::Cons(minimum, rb_inorder(rb_remove_min(tree))) by {
        apply(rb_min_list_splits_inorder(tree));
        rewrite(rb_inorder(tree), list::append(rb_min_list(tree), rb_inorder(rb_remove_min(tree))));
        rewrite(rb_min_list(tree), List::Cons(minimum, List::Nil));
        reveal(list::append(
            List::Cons(minimum, List::Nil),
            rb_inorder(rb_remove_min(tree))));
        rewrite(list::append(
            List::Cons(minimum, List::Nil),
            rb_inorder(rb_remove_min(tree))), List<struct rb_node*>::Cons(minimum, click::list::append(List<struct rb_node*>::Nil(), rb_inorder(rb_remove_min(tree)))));
        reveal(list::append(List::Nil, rb_inorder(rb_remove_min(tree))));
        rewrite(list::append(List::Nil, rb_inorder(rb_remove_min(tree))), rb_inorder(rb_remove_min(tree)));
        close();
    }
}

theorem rb_remove_min_is_inorder_tail(tree: RbTree, minimum: struct rb_node*) {
    requires rb_min_list(tree)
        == List::Cons(minimum, List::Nil);

    ensures rb_inorder(rb_remove_min(tree)) == list_tail(rb_inorder(tree)) by {
        apply(rb_remove_min_drops_head(tree, minimum));
        rewrite(rb_inorder(tree), List::Cons(minimum, rb_inorder(rb_remove_min(tree))));
        reveal(list_tail(List::Cons(minimum,
            rb_inorder(rb_remove_min(tree)))));
        rewrite(list_tail(List::Cons(minimum,
            rb_inorder(rb_remove_min(tree)))), rb_inorder(rb_remove_min(tree)));
        close();
    }
}

theorem rb_erase_two_child_splice(erased: struct rb_node*, successor: struct rb_node*,
                                  parent: struct rb_node*, color: Color,
                                  left: RbTree, right: RbTree) {
    requires rb_min_list(right)
        == List::Cons(successor, List::Nil);

    ensures rb_inorder(RbTree::Node(successor, parent, color,
            rb_reparent(left, successor),
            rb_reparent(rb_remove_min(right), successor)))
        == list::append(rb_inorder(left), rb_inorder(right)) by {
        reveal(rb_inorder(RbTree::Node(successor, parent, color,
            rb_reparent(left, successor),
            rb_reparent(rb_remove_min(right), successor))));
        rewrite(rb_inorder(RbTree::Node(successor, parent, color,
            rb_reparent(left, successor),
            rb_reparent(rb_remove_min(right), successor))), click::list::append(rb_inorder(rb_reparent(left, successor)), List<struct rb_node*>::Cons(successor, rb_inorder(rb_reparent(rb_remove_min(right), successor)))));
        apply(rb_reparent_preserves_inorder(left, successor));
        rewrite(rb_inorder(rb_reparent(left, successor)), rb_inorder(left));
        apply(rb_reparent_preserves_inorder(rb_remove_min(right), successor));
        rewrite(rb_inorder(rb_reparent(rb_remove_min(right), successor)), rb_inorder(rb_remove_min(right)));
        apply(rb_min_list_splits_inorder(right));
        rewrite(rb_inorder(right), list::append(rb_min_list(right), rb_inorder(rb_remove_min(right))));
        rewrite(rb_min_list(right), List::Cons(successor, List::Nil));
        reveal(list::append(
            List::Cons(successor, List::Nil),
            rb_inorder(rb_remove_min(right))));
        rewrite(list::append(
            List::Cons(successor, List::Nil),
            rb_inorder(rb_remove_min(right))), List<struct rb_node*>::Cons(successor, click::list::append(List<struct rb_node*>::Nil(), rb_inorder(rb_remove_min(right)))));
        reveal(list::append(List::Nil, rb_inorder(rb_remove_min(right))));
        rewrite(list::append(List::Nil, rb_inorder(rb_remove_min(right))), rb_inorder(rb_remove_min(right)));
        close();
    }
}

function rb_node_is(a: struct rb_node*, b: struct rb_node*) -> int32 {
    if a == b { 1 } else { 0 }
}

function rb_parent_is(tree: RbTree, p: struct rb_node*) -> int32 {
    match tree {
        RbTree::Empty => 1,
        RbTree::Node(node, parent, color, left, right) =>
            if parent == p { 1 } else { 0 },
    }
}

function rb_parent_consistent(t: RbTree, p: struct rb_node*) -> int32
    decreases t
{
    match t {
        RbTree::Empty => 1,
        RbTree::Node(node, parent, color, left, right) =>
            if rb_parent_consistent(left, node) == 1 {
                if rb_parent_consistent(right, node) == 1 {
                    if rb_node_is(parent, p) == 1 { 1 } else { 0 }
                } else {
                    0
                }
            } else {
                0
            },
    }
}

function rb_leaf(node: struct rb_node*, parent: struct rb_node*) -> RbTree {
    RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)
}

theorem rb_node_is_reflexive(a: struct rb_node*) {
    ensures rb_node_is(a, a) == 1 by {
        reveal(rb_node_is(a, a));
        rewrite(rb_node_is(a, a), ((if a == a { 1 } else { 0 }) as int32));
        close();
    }
}

theorem rb_node_is_equal(a: struct rb_node*, b: struct rb_node*) {
    requires a == b;

    ensures rb_node_is(a, b) == 1 by {
        reveal(rb_node_is(a, b));
        rewrite(rb_node_is(a, b), ((if a == b { 1 } else { 0 }) as int32));
        close();
    }
}

theorem rb_node_is_same(a: struct rb_node*, b: struct rb_node*) {
    requires rb_node_is(a, b) == 1;

    ensures a == b;
}

theorem rb_parent_is_node_is(node: struct rb_node*, parent: struct rb_node*, color: Color,
                             left: RbTree, right: RbTree, p: struct rb_node*) {
    ensures rb_parent_is(RbTree::Node(node, parent, color, left, right), p)
        == rb_node_is(parent, p) by {
        reveal(rb_parent_is(RbTree::Node(node, parent, color, left, right), p));
        rewrite(rb_parent_is(RbTree::Node(node, parent, color, left, right), p), ((if parent == p { 1 } else { 0 }) as int32));
        reveal(rb_node_is(parent, p));
        rewrite(rb_node_is(parent, p), ((if parent == p { 1 } else { 0 }) as int32));
        close();
    }
}

theorem rb_reparent_parent_is(tree: RbTree, p: struct rb_node*) {
    ensures rb_parent_is(rb_reparent(tree, p), p) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, p));
                rewrite(rb_reparent(RbTree::Empty, p), RbTree::Empty());
                reveal(rb_parent_is(RbTree::Empty, p));
                rewrite(rb_parent_is(RbTree::Empty, p), (1 as int32));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), p));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), p), RbTree::Node(node, p, color, left, right));
                apply(rb_parent_is_node_is(node, p, color, left, right, p));
                apply(rb_node_is_reflexive(p));
                rewrite(rb_parent_is(RbTree::Node(node, p, color, left, right), p), rb_node_is(p, p));
                close();
            }
        }
    }
}

theorem rb_parent_consistent_empty(p: struct rb_node*) {
    ensures rb_parent_consistent(RbTree::Empty, p) == 1 by {
        reveal(rb_parent_consistent(RbTree::Empty, p));
        rewrite(rb_parent_consistent(RbTree::Empty, p), (1 as int32));
        close();
    }
}

theorem rb_parent_consistent_node(node: struct rb_node*, parent: struct rb_node*, color: Color,
                                  left: RbTree, right: RbTree, p: struct rb_node*) {
    requires rb_node_is(parent, p) == 1;
    requires rb_parent_consistent(left, node) == 1;
    requires rb_parent_consistent(right, node) == 1;

    ensures rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1 by {
        reveal(rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p));
        rewrite(rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p), ((if rb_parent_consistent(left, node) == 1 { (if rb_parent_consistent(right, node) == 1 { (if rb_node_is(parent, p) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(rb_node_is(parent, p), 1);
        rewrite(rb_parent_consistent(left, node), 1);
        rewrite(rb_parent_consistent(right, node), 1);
        close();
    }
}

theorem rb_parent_consistent_node_left(node: struct rb_node*, parent: struct rb_node*,
                                       color: Color, left: RbTree, right: RbTree,
                                       p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1;

    ensures rb_parent_consistent(left, node) == 1;
}

theorem rb_parent_consistent_node_right(node: struct rb_node*, parent: struct rb_node*,
                                        color: Color, left: RbTree, right: RbTree,
                                        p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1;

    ensures rb_parent_consistent(right, node) == 1;
}

theorem rb_parent_consistent_node_parent(node: struct rb_node*, parent: struct rb_node*,
                                         color: Color, left: RbTree, right: RbTree,
                                         p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1;

    ensures rb_node_is(parent, p) == 1;
}

theorem rb_reparent_parent_consistent_at(tree: RbTree, p: struct rb_node*,
                                         new_parent: struct rb_node*, q: struct rb_node*) {
    requires rb_parent_consistent(tree, p) == 1;
    requires rb_node_is(new_parent, q) == 1;

    ensures rb_parent_consistent(rb_reparent(tree, new_parent), q) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty());
                apply(rb_parent_consistent_empty(q));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_parent_consistent_node_left(node, parent, color, left, right, p));
                apply(rb_parent_consistent_node_right(node, parent, color, left, right, p));
                apply(rb_parent_consistent_node(node, new_parent, color, left, right, q));
                reveal(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent));
                rewrite(rb_reparent(RbTree::Node(node, parent, color, left, right), new_parent), RbTree::Node(node, new_parent, color, left, right));
                close();
            }
        }
    }
}

theorem rb_reparent_parent_consistent(tree: RbTree, p: struct rb_node*,
                                      new_parent: struct rb_node*) {
    requires rb_parent_consistent(tree, p) == 1;

    ensures rb_parent_consistent(rb_reparent(tree, new_parent), new_parent) == 1 by {
        apply(rb_node_is_reflexive(new_parent));
        apply(rb_reparent_parent_consistent_at(tree, p, new_parent, new_parent));
        close();
    }
}

theorem rb_rotate_left_node_parent_consistent(node: struct rb_node*, parent: struct rb_node*,
                                              color: Color, left: RbTree, right: RbTree,
                                              p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1;

    ensures rb_parent_consistent(
        rb_rotate_left(RbTree::Node(node, parent, color, left, right)), p) == 1 by {
        let ih = induct(right);
        match right {
            RbTree::Empty => {
                reveal(rb_rotate_left(RbTree::Node(node, parent, color, left, RbTree::Empty)));
                rewrite(rb_rotate_left(RbTree::Node(node, parent, color, left, RbTree::Empty)), RbTree::Node(node, parent, color, left, RbTree::Empty()));
                close();
            }
            RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right) => {
                apply(rb_parent_consistent_node_left(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right), p));
                apply(rb_parent_consistent_node_right(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right), p));
                apply(rb_parent_consistent_node_parent(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right), p));
                apply(rb_parent_consistent_node_left(pivot, pivot_parent, pivot_color,
                    middle, far_right, node));
                apply(rb_parent_consistent_node_right(pivot, pivot_parent, pivot_color,
                    middle, far_right, node));
                apply(rb_reparent_parent_consistent(middle, pivot, node));
                apply(rb_node_is_reflexive(pivot));
                apply(rb_parent_consistent_node(node, pivot, color, left,
                    rb_reparent(middle, node), pivot));
                apply(rb_parent_consistent_node(pivot, parent, pivot_color,
                    RbTree::Node(node, pivot, color, left, rb_reparent(middle, node)),
                    far_right, p));
                reveal(rb_rotate_left(RbTree::Node(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right))));
                rewrite(rb_rotate_left(RbTree::Node(node, parent, color, left,
                    RbTree::Node(pivot, pivot_parent, pivot_color, middle, far_right))), RbTree::Node(pivot, parent, pivot_color, RbTree::Node(node, pivot, color, left, rb_reparent(middle, node)), far_right));
                close();
            }
        }
    }
}

theorem rb_rotate_left_parent_consistent(tree: RbTree, p: struct rb_node*) {
    requires rb_parent_consistent(tree, p) == 1;

    ensures rb_parent_consistent(rb_rotate_left(tree), p) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_rotate_left(RbTree::Empty));
                rewrite(rb_rotate_left(RbTree::Empty), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_rotate_left_node_parent_consistent(node, parent, color, left, right, p));
                close();
            }
        }
    }
}

theorem rb_rotate_right_node_parent_consistent(node: struct rb_node*, parent: struct rb_node*,
                                               color: Color, left: RbTree, right: RbTree,
                                               p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1;

    ensures rb_parent_consistent(
        rb_rotate_right(RbTree::Node(node, parent, color, left, right)), p) == 1 by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                reveal(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                rewrite(rb_rotate_right(RbTree::Node(node, parent, color, RbTree::Empty, right)), RbTree::Node(node, parent, color, RbTree::Empty(), right));
                close();
            }
            RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle) => {
                apply(rb_parent_consistent_node_left(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right, p));
                apply(rb_parent_consistent_node_right(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right, p));
                apply(rb_parent_consistent_node_parent(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right, p));
                apply(rb_parent_consistent_node_left(pivot, pivot_parent, pivot_color,
                    far_left, middle, node));
                apply(rb_parent_consistent_node_right(pivot, pivot_parent, pivot_color,
                    far_left, middle, node));
                apply(rb_reparent_parent_consistent(middle, pivot, node));
                apply(rb_node_is_reflexive(pivot));
                apply(rb_parent_consistent_node(node, pivot, color,
                    rb_reparent(middle, node), right, pivot));
                apply(rb_parent_consistent_node(pivot, parent, pivot_color, far_left,
                    RbTree::Node(node, pivot, color, rb_reparent(middle, node), right), p));
                reveal(rb_rotate_right(RbTree::Node(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right)));
                rewrite(rb_rotate_right(RbTree::Node(node, parent, color,
                    RbTree::Node(pivot, pivot_parent, pivot_color, far_left, middle), right)), RbTree::Node(pivot, parent, pivot_color, far_left, RbTree::Node(node, pivot, color, rb_reparent(middle, node), right)));
                close();
            }
        }
    }
}

theorem rb_rotate_right_parent_consistent(tree: RbTree, p: struct rb_node*) {
    requires rb_parent_consistent(tree, p) == 1;

    ensures rb_parent_consistent(rb_rotate_right(tree), p) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_rotate_right(RbTree::Empty));
                rewrite(rb_rotate_right(RbTree::Empty), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_rotate_right_node_parent_consistent(node, parent, color, left, right, p));
                close();
            }
        }
    }
}

theorem rb_recolor_parent_consistent(tree: RbTree, color: Color, p: struct rb_node*) {
    requires rb_parent_consistent(tree, p) == 1;

    ensures rb_parent_consistent(rb_recolor(tree, color), p) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor(RbTree::Empty, color));
                rewrite(rb_recolor(RbTree::Empty, color), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, old_color, left, right) => {
                apply(rb_parent_consistent_node_left(node, parent, old_color, left, right, p));
                apply(rb_parent_consistent_node_right(node, parent, old_color, left, right, p));
                apply(rb_parent_consistent_node_parent(node, parent, old_color, left, right, p));
                apply(rb_parent_consistent_node(node, parent, color, left, right, p));
                reveal(rb_recolor(RbTree::Node(node, parent, old_color, left, right), color));
                rewrite(rb_recolor(RbTree::Node(node, parent, old_color, left, right), color), RbTree::Node(node, parent, color, left, right));
                close();
            }
        }
    }
}

theorem rb_leaf_parent_consistent(node: struct rb_node*, parent: struct rb_node*) {
    ensures rb_parent_consistent(rb_leaf(node, parent), parent) == 1 by {
        apply(rb_parent_consistent_empty(node));
        apply(rb_node_is_reflexive(parent));
        apply(rb_parent_consistent_node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty,
            parent));
        reveal(rb_leaf(node, parent));
        rewrite(rb_leaf(node, parent), RbTree::Node(node, parent, Color::Red(), RbTree::Empty(), RbTree::Empty()));
        close();
    }
}

theorem rb_insert_leaf_left_parent_consistent(node: struct rb_node*, parent: struct rb_node*,
                                              color: Color, right: RbTree,
                                              fresh: struct rb_node*, p: struct rb_node*) {
    requires rb_parent_consistent(
        RbTree::Node(node, parent, color, RbTree::Empty, right), p) == 1;

    ensures rb_parent_consistent(
        RbTree::Node(node, parent, color, rb_leaf(fresh, node), right), p) == 1 by {
        apply(rb_parent_consistent_node_right(node, parent, color, RbTree::Empty, right, p));
        apply(rb_parent_consistent_node_parent(node, parent, color, RbTree::Empty, right, p));
        apply(rb_leaf_parent_consistent(fresh, node));
        apply(rb_parent_consistent_node(node, parent, color, rb_leaf(fresh, node), right, p));
        close();
    }
}

theorem rb_insert_leaf_right_parent_consistent(node: struct rb_node*, parent: struct rb_node*,
                                               color: Color, left: RbTree,
                                               fresh: struct rb_node*, p: struct rb_node*) {
    requires rb_parent_consistent(
        RbTree::Node(node, parent, color, left, RbTree::Empty), p) == 1;

    ensures rb_parent_consistent(
        RbTree::Node(node, parent, color, left, rb_leaf(fresh, node)), p) == 1 by {
        apply(rb_parent_consistent_node_left(node, parent, color, left, RbTree::Empty, p));
        apply(rb_parent_consistent_node_parent(node, parent, color, left, RbTree::Empty, p));
        apply(rb_leaf_parent_consistent(fresh, node));
        apply(rb_parent_consistent_node(node, parent, color, left, rb_leaf(fresh, node), p));
        close();
    }
}

theorem rb_remove_min_node_parent_consistent(node: struct rb_node*, parent: struct rb_node*,
                                             color: Color, left: RbTree, right: RbTree,
                                             p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1;
    requires rb_parent_consistent(rb_remove_min(left), node) == 1;

    ensures rb_parent_consistent(
        rb_remove_min(RbTree::Node(node, parent, color, left, right)), p) == 1 by {
        let ih = induct(left);
        match left {
            RbTree::Empty => {
                apply(rb_parent_consistent_node_right(node, parent, color, RbTree::Empty,
                    right, p));
                apply(rb_parent_consistent_node_parent(node, parent, color, RbTree::Empty,
                    right, p));
                apply(rb_reparent_parent_consistent_at(right, node, parent, p));
                reveal(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)));
                rewrite(rb_remove_min(RbTree::Node(node, parent, color, RbTree::Empty, right)), rb_reparent(right, parent));
                close();
            }
            RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right) => {
                apply(rb_parent_consistent_node_right(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right, p));
                apply(rb_parent_consistent_node_parent(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right, p));
                apply(rb_parent_consistent_node(node, parent, color,
                    rb_remove_min(RbTree::Node(inner_node, inner_parent, inner_color,
                        inner_left, inner_right)),
                    right, p));
                reveal(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)));
                rewrite(rb_remove_min(RbTree::Node(node, parent, color,
                    RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right),
                    right)), RbTree::Node(node, parent, color, rb_remove_min(RbTree::Node(inner_node, inner_parent, inner_color, inner_left, inner_right)), right));
                close();
            }
        }
    }
}

theorem rb_remove_min_parent_consistent(tree: RbTree, p: struct rb_node*) {
    requires rb_parent_consistent(tree, p) == 1;

    ensures rb_parent_consistent(rb_remove_min(tree), p) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_remove_min(RbTree::Empty));
                rewrite(rb_remove_min(RbTree::Empty), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_parent_consistent_node_left(node, parent, color, left, right, p));
                apply(ih(left, node));
                apply(rb_remove_min_node_parent_consistent(node, parent, color, left, right, p));
                close();
            }
        }
    }
}

theorem rb_erase_two_child_splice_parent_consistent(erased: struct rb_node*,
                                                    successor: struct rb_node*,
                                                    parent: struct rb_node*, color: Color,
                                                    left: RbTree, right: RbTree,
                                                    p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(erased, parent, color, left, right), p) == 1;

    ensures rb_parent_consistent(RbTree::Node(successor, parent, color,
            rb_reparent(left, successor),
            rb_reparent(rb_remove_min(right), successor)), p) == 1 by {
        apply(rb_parent_consistent_node_left(erased, parent, color, left, right, p));
        apply(rb_parent_consistent_node_right(erased, parent, color, left, right, p));
        apply(rb_parent_consistent_node_parent(erased, parent, color, left, right, p));
        apply(rb_reparent_parent_consistent(left, erased, successor));
        apply(rb_remove_min_parent_consistent(right, erased));
        apply(rb_reparent_parent_consistent(rb_remove_min(right), erased, successor));
        apply(rb_parent_consistent_node(successor, parent, color,
            rb_reparent(left, successor),
            rb_reparent(rb_remove_min(right), successor), p));
        close();
    }
}

function plug(ctx: Context, sub: RbTree) -> RbTree
    decreases ctx
{
    match ctx {
        Context::Top => sub,
        Context::Left(identity, grandparent, color, sibling_model, up_model) =>
            plug(up_model, RbTree::Node(identity, grandparent, color, sub, sibling_model)),
        Context::Right(identity, grandparent, color, sibling_model, up_model) =>
            plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, sub)),
    }
}

// Join the successor descent spine to the context above the erased node.
function ctx_concat(inner: Context, outer: Context) -> Context
    decreases inner
{
    match inner {
        Context::Top => outer,
        Context::Left(id, parent, color, sibling, up) =>
            Context::Left(id, parent, color, sibling, ctx_concat(up, outer)),
        Context::Right(id, parent, color, sibling, up) =>
            Context::Right(id, parent, color, sibling, ctx_concat(up, outer)),
    }
}

theorem plug_ctx_concat(inner: Context, outer: Context, sub: RbTree) {
    ensures plug(ctx_concat(inner, outer), sub) == plug(outer, plug(inner, sub)) by {
        let ih = induct(inner);
        match inner {
            Context::Top => {
                reveal(ctx_concat(Context::Top, outer));
                rewrite(ctx_concat(Context::Top, outer), outer);
                reveal(plug(Context::Top, sub));
                rewrite(plug(Context::Top, sub), sub);
                close();
            }
            Context::Left(id, parent, color, sibling, up) => {
                apply(ih(up, outer, RbTree::Node(id, parent, color, sub, sibling)));
                reveal(ctx_concat(Context::Left(id, parent, color, sibling, up), outer));
                rewrite(ctx_concat(Context::Left(id, parent, color, sibling, up), outer), Context::Left(id, parent, color, sibling, ctx_concat(up, outer)));
                reveal(plug(Context::Left(id, parent, color, sibling, ctx_concat(up, outer)), sub));
                rewrite(plug(Context::Left(id, parent, color, sibling, ctx_concat(up, outer)), sub), plug(ctx_concat(up, outer), RbTree::Node(id, parent, color, sub, sibling)));
                reveal(plug(Context::Left(id, parent, color, sibling, up), sub));
                rewrite(plug(Context::Left(id, parent, color, sibling, up), sub), plug(up, RbTree::Node(id, parent, color, sub, sibling)));
                close();
            }
            Context::Right(id, parent, color, sibling, up) => {
                apply(ih(up, outer, RbTree::Node(id, parent, color, sibling, sub)));
                reveal(ctx_concat(Context::Right(id, parent, color, sibling, up), outer));
                rewrite(ctx_concat(Context::Right(id, parent, color, sibling, up), outer), Context::Right(id, parent, color, sibling, ctx_concat(up, outer)));
                reveal(plug(Context::Right(id, parent, color, sibling, ctx_concat(up, outer)), sub));
                rewrite(plug(Context::Right(id, parent, color, sibling, ctx_concat(up, outer)), sub), plug(ctx_concat(up, outer), RbTree::Node(id, parent, color, sibling, sub)));
                reveal(plug(Context::Right(id, parent, color, sibling, up), sub));
                rewrite(plug(Context::Right(id, parent, color, sibling, up), sub), plug(up, RbTree::Node(id, parent, color, sibling, sub)));
                close();
            }
        }
    }
}

function ctx_consistent(ctx: Context, sub: RbTree, root_parent: struct rb_node*) -> int32
    decreases ctx
{
    match ctx {
        Context::Top => if rb_parent_consistent(sub, root_parent) == 1 { 1 } else { 0 },
        Context::Left(identity, grandparent, color, sibling_model, up_model) =>
            if rb_parent_consistent(sub, identity) == 1 {
                if rb_parent_consistent(sibling_model, identity) == 1 {
                    if ctx_consistent(up_model,
                            RbTree::Node(identity, grandparent, color, sub, sibling_model),
                            root_parent) == 1 {
                        1
                    } else {
                        0
                    }
                } else {
                    0
                }
            } else {
                0
            },
        Context::Right(identity, grandparent, color, sibling_model, up_model) =>
            if rb_parent_consistent(sub, identity) == 1 {
                if rb_parent_consistent(sibling_model, identity) == 1 {
                    if ctx_consistent(up_model,
                            RbTree::Node(identity, grandparent, color, sibling_model, sub),
                            root_parent) == 1 {
                        1
                    } else {
                        0
                    }
                } else {
                    0
                }
            } else {
                0
            },
    }
}

theorem plug_inorder_transport(ctx: Context, a: RbTree, b: RbTree) {
    requires rb_inorder(a) == rb_inorder(b);

    ensures rb_inorder(plug(ctx, a)) == rb_inorder(plug(ctx, b)) by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(plug(Context::Top, a));
                rewrite(plug(Context::Top, a), a);
                reveal(plug(Context::Top, b));
                rewrite(plug(Context::Top, b), b);
                close();
            }
            Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                have rb_inorder(RbTree::Node(identity, grandparent, color, a, sibling_model))
                    == rb_inorder(RbTree::Node(identity, grandparent, color, b, sibling_model)) by {
                    reveal(rb_inorder(
                        RbTree::Node(identity, grandparent, color, a, sibling_model)));
                    rewrite(rb_inorder(
                        RbTree::Node(identity, grandparent, color, a, sibling_model)), click::list::append(rb_inorder(a), List<struct rb_node*>::Cons(identity, rb_inorder(sibling_model))));
                    reveal(rb_inorder(
                        RbTree::Node(identity, grandparent, color, b, sibling_model)));
                    rewrite(rb_inorder(
                        RbTree::Node(identity, grandparent, color, b, sibling_model)), click::list::append(rb_inorder(b), List<struct rb_node*>::Cons(identity, rb_inorder(sibling_model))));
                    rewrite(rb_inorder(a), rb_inorder(b));
                    close();
                }
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, a, sibling_model),
                    RbTree::Node(identity, grandparent, color, b, sibling_model)));
                reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    a));
                rewrite(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    a), plug(up_model, RbTree::Node(identity, grandparent, color, a, sibling_model)));
                reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    b));
                rewrite(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    b), plug(up_model, RbTree::Node(identity, grandparent, color, b, sibling_model)));
                close();
            }
            Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                have rb_inorder(RbTree::Node(identity, grandparent, color, sibling_model, a))
                    == rb_inorder(RbTree::Node(identity, grandparent, color, sibling_model, b)) by {
                    reveal(rb_inorder(
                        RbTree::Node(identity, grandparent, color, sibling_model, a)));
                    rewrite(rb_inorder(
                        RbTree::Node(identity, grandparent, color, sibling_model, a)), click::list::append(rb_inorder(sibling_model), List<struct rb_node*>::Cons(identity, rb_inorder(a))));
                    reveal(rb_inorder(
                        RbTree::Node(identity, grandparent, color, sibling_model, b)));
                    rewrite(rb_inorder(
                        RbTree::Node(identity, grandparent, color, sibling_model, b)), click::list::append(rb_inorder(sibling_model), List<struct rb_node*>::Cons(identity, rb_inorder(b))));
                    rewrite(rb_inorder(a), rb_inorder(b));
                    close();
                }
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sibling_model, a),
                    RbTree::Node(identity, grandparent, color, sibling_model, b)));
                reveal(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    a));
                rewrite(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    a), plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, a)));
                reveal(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    b));
                rewrite(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    b), plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, b)));
                close();
            }
        }
    }
}

theorem ctx_consistent_top(sub: RbTree, root_parent: struct rb_node*) {
    requires ctx_consistent(Context::Top, sub, root_parent) == 1;

    ensures rb_parent_consistent(sub, root_parent) == 1;
}

theorem ctx_consistent_top_frame(sub: RbTree, root_parent: struct rb_node*) {
    requires rb_parent_consistent(sub, root_parent) == 1;

    ensures ctx_consistent(Context::Top, sub, root_parent) == 1 by {
        reveal(ctx_consistent(Context::Top, sub, root_parent));
        rewrite(ctx_consistent(Context::Top, sub, root_parent), ((if rb_parent_consistent(sub, root_parent) == 1 { 1 } else { 0 }) as int32));
        close();
    }
}

theorem ctx_consistent_left_focus(identity: struct rb_node*, grandparent: struct rb_node*,
                                  color: Color, sibling_model: RbTree, up_model: Context,
                                  sub: RbTree, root_parent: struct rb_node*) {
    requires ctx_consistent(
        Context::Left(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1;

    ensures rb_parent_consistent(sub, identity) == 1;
}

theorem ctx_consistent_left_sibling(identity: struct rb_node*, grandparent: struct rb_node*,
                                    color: Color, sibling_model: RbTree, up_model: Context,
                                    sub: RbTree, root_parent: struct rb_node*) {
    requires ctx_consistent(
        Context::Left(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1;

    ensures rb_parent_consistent(sibling_model, identity) == 1;
}

theorem ctx_consistent_left_up(identity: struct rb_node*, grandparent: struct rb_node*,
                               color: Color, sibling_model: RbTree, up_model: Context,
                               sub: RbTree, root_parent: struct rb_node*) {
    requires ctx_consistent(
        Context::Left(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1;

    ensures ctx_consistent(up_model,
        RbTree::Node(identity, grandparent, color, sub, sibling_model), root_parent) == 1 by {
        if ctx_consistent(up_model,
                RbTree::Node(identity, grandparent, color, sub, sibling_model),
                root_parent) == 1 {
            close();
        } else {
            apply(ctx_consistent_left_focus(identity, grandparent, color, sibling_model,
                up_model, sub, root_parent));
            apply(ctx_consistent_left_sibling(identity, grandparent, color, sibling_model,
                up_model, sub, root_parent));
            have ctx_consistent(
                Context::Left(identity, grandparent, color, sibling_model, up_model),
                sub, root_parent) != 1 by {
                reveal(ctx_consistent(
                    Context::Left(identity, grandparent, color, sibling_model, up_model),
                    sub, root_parent));
                rewrite(ctx_consistent(
                    Context::Left(identity, grandparent, color, sibling_model, up_model),
                    sub, root_parent), ((if rb_parent_consistent(sub, identity) == 1 { (if rb_parent_consistent(sibling_model, identity) == 1 { (if ctx_consistent(up_model, RbTree::Node(identity, grandparent, color, sub, sibling_model), root_parent) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                rewrite(rb_parent_consistent(sub, identity), 1);
                rewrite(rb_parent_consistent(sibling_model, identity), 1);
                have (if ctx_consistent(up_model,
                    RbTree::Node(identity, grandparent, color, sub, sibling_model), root_parent) == 1
                    { 1 } else { 0 }) == 0 by close();
                rewrite((if ctx_consistent(up_model,
                    RbTree::Node(identity, grandparent, color, sub, sibling_model), root_parent) == 1
                    { 1 } else { 0 }), 0);
                close();
            }
            close();
        }
    }
}

theorem ctx_consistent_left_frame(identity: struct rb_node*, grandparent: struct rb_node*,
                                  color: Color, sibling_model: RbTree, up_model: Context,
                                  sub: RbTree, root_parent: struct rb_node*) {
    requires rb_parent_consistent(sub, identity) == 1;
    requires rb_parent_consistent(sibling_model, identity) == 1;
    requires ctx_consistent(up_model,
        RbTree::Node(identity, grandparent, color, sub, sibling_model), root_parent) == 1;

    ensures ctx_consistent(
        Context::Left(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1 by {
        reveal(ctx_consistent(
            Context::Left(identity, grandparent, color, sibling_model, up_model),
            sub, root_parent));
        rewrite(ctx_consistent(
            Context::Left(identity, grandparent, color, sibling_model, up_model),
            sub, root_parent), ((if rb_parent_consistent(sub, identity) == 1 { (if rb_parent_consistent(sibling_model, identity) == 1 { (if ctx_consistent(up_model, RbTree::Node(identity, grandparent, color, sub, sibling_model), root_parent) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        deduce(
            rb_parent_consistent(sub, identity) == 1,
            rb_parent_consistent(sibling_model, identity) == 1,
            ctx_consistent(up_model,
                RbTree::Node(identity, grandparent, color, sub, sibling_model),
                root_parent) == 1
        );
    }
}

theorem ctx_consistent_right_focus(identity: struct rb_node*, grandparent: struct rb_node*,
                                   color: Color, sibling_model: RbTree, up_model: Context,
                                   sub: RbTree, root_parent: struct rb_node*) {
    requires ctx_consistent(
        Context::Right(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1;

    ensures rb_parent_consistent(sub, identity) == 1;
}

theorem ctx_consistent_right_sibling(identity: struct rb_node*, grandparent: struct rb_node*,
                                     color: Color, sibling_model: RbTree, up_model: Context,
                                     sub: RbTree, root_parent: struct rb_node*) {
    requires ctx_consistent(
        Context::Right(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1;

    ensures rb_parent_consistent(sibling_model, identity) == 1;
}

theorem ctx_consistent_right_up(identity: struct rb_node*, grandparent: struct rb_node*,
                                color: Color, sibling_model: RbTree, up_model: Context,
                                sub: RbTree, root_parent: struct rb_node*) {
    requires ctx_consistent(
        Context::Right(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1;

    ensures ctx_consistent(up_model,
        RbTree::Node(identity, grandparent, color, sibling_model, sub), root_parent) == 1 by {
        if ctx_consistent(up_model,
                RbTree::Node(identity, grandparent, color, sibling_model, sub),
                root_parent) == 1 {
            close();
        } else {
            apply(ctx_consistent_right_focus(identity, grandparent, color, sibling_model,
                up_model, sub, root_parent));
            apply(ctx_consistent_right_sibling(identity, grandparent, color, sibling_model,
                up_model, sub, root_parent));
            have ctx_consistent(
                Context::Right(identity, grandparent, color, sibling_model, up_model),
                sub, root_parent) != 1 by {
                reveal(ctx_consistent(
                    Context::Right(identity, grandparent, color, sibling_model, up_model),
                    sub, root_parent));
                rewrite(ctx_consistent(
                    Context::Right(identity, grandparent, color, sibling_model, up_model),
                    sub, root_parent), ((if rb_parent_consistent(sub, identity) == 1 { (if rb_parent_consistent(sibling_model, identity) == 1 { (if ctx_consistent(up_model, RbTree::Node(identity, grandparent, color, sibling_model, sub), root_parent) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                rewrite(rb_parent_consistent(sub, identity), 1);
                rewrite(rb_parent_consistent(sibling_model, identity), 1);
                have (if ctx_consistent(up_model,
                    RbTree::Node(identity, grandparent, color, sibling_model, sub), root_parent) == 1
                    { 1 } else { 0 }) == 0 by close();
                rewrite((if ctx_consistent(up_model,
                    RbTree::Node(identity, grandparent, color, sibling_model, sub), root_parent) == 1
                    { 1 } else { 0 }), 0);
                close();
            }
            close();
        }
    }
}

theorem ctx_consistent_right_frame(identity: struct rb_node*, grandparent: struct rb_node*,
                                   color: Color, sibling_model: RbTree, up_model: Context,
                                   sub: RbTree, root_parent: struct rb_node*) {
    requires rb_parent_consistent(sub, identity) == 1;
    requires rb_parent_consistent(sibling_model, identity) == 1;
    requires ctx_consistent(up_model,
        RbTree::Node(identity, grandparent, color, sibling_model, sub), root_parent) == 1;

    ensures ctx_consistent(
        Context::Right(identity, grandparent, color, sibling_model, up_model),
        sub, root_parent) == 1 by {
        reveal(ctx_consistent(
            Context::Right(identity, grandparent, color, sibling_model, up_model),
            sub, root_parent));
        rewrite(ctx_consistent(
            Context::Right(identity, grandparent, color, sibling_model, up_model),
            sub, root_parent), ((if rb_parent_consistent(sub, identity) == 1 { (if rb_parent_consistent(sibling_model, identity) == 1 { (if ctx_consistent(up_model, RbTree::Node(identity, grandparent, color, sibling_model, sub), root_parent) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        deduce(
            rb_parent_consistent(sub, identity) == 1,
            rb_parent_consistent(sibling_model, identity) == 1,
            ctx_consistent(up_model,
                RbTree::Node(identity, grandparent, color, sibling_model, sub),
                root_parent) == 1
        );
    }
}

theorem plug_parent_consistent_transport(ctx: Context, sub: RbTree,
                                         root_parent: struct rb_node*) {
    requires ctx_consistent(ctx, sub, root_parent) == 1;

    ensures rb_parent_consistent(plug(ctx, sub), root_parent) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_consistent_top(sub, root_parent));
                reveal(plug(Context::Top, sub));
                rewrite(plug(Context::Top, sub), sub);
                close();
            }
            Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_consistent_left_up(identity, grandparent, color, sibling_model,
                    up_model, sub, root_parent));
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sub, sibling_model),
                    root_parent));
                reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    sub));
                rewrite(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    sub), plug(up_model, RbTree::Node(identity, grandparent, color, sub, sibling_model)));
                close();
            }
            Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_consistent_right_up(identity, grandparent, color, sibling_model,
                    up_model, sub, root_parent));
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sibling_model, sub),
                    root_parent));
                reveal(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    sub));
                rewrite(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    sub), plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, sub)));
                close();
            }
        }
    }
}

theorem ctx_consistent_node_children(ctx: Context, node: struct rb_node*,
                                     parent: struct rb_node*, color: Color,
                                     left: RbTree, right: RbTree,
                                     root_parent: struct rb_node*) {
    requires ctx_consistent(ctx, RbTree::Node(node, parent, color, left, right),
        root_parent) == 1;

    ensures rb_parent_consistent(left, node) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_consistent_top(RbTree::Node(node, parent, color, left, right),
                    root_parent));
                apply(rb_parent_consistent_node_left(node, parent, color, left, right,
                    root_parent));
                close();
            }
            Context::Left(identity, grandparent, fcolor, sibling_model, up_model) => {
                apply(ctx_consistent_left_focus(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(rb_parent_consistent_node_left(node, parent, color, left, right,
                    identity));
                close();
            }
            Context::Right(identity, grandparent, fcolor, sibling_model, up_model) => {
                apply(ctx_consistent_right_focus(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(rb_parent_consistent_node_left(node, parent, color, left, right,
                    identity));
                close();
            }
        }
    }

    ensures rb_parent_consistent(right, node) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_consistent_top(RbTree::Node(node, parent, color, left, right),
                    root_parent));
                apply(rb_parent_consistent_node_right(node, parent, color, left, right,
                    root_parent));
                close();
            }
            Context::Left(identity, grandparent, fcolor, sibling_model, up_model) => {
                apply(ctx_consistent_left_focus(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(rb_parent_consistent_node_right(node, parent, color, left, right,
                    identity));
                close();
            }
            Context::Right(identity, grandparent, fcolor, sibling_model, up_model) => {
                apply(ctx_consistent_right_focus(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(rb_parent_consistent_node_right(node, parent, color, left, right,
                    identity));
                close();
            }
        }
    }
}

theorem plug_parent_consistent_ctx(ctx: Context, sub: RbTree, root_parent: struct rb_node*) {
    requires rb_parent_consistent(plug(ctx, sub), root_parent) == 1;

    ensures ctx_consistent(ctx, sub, root_parent) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(plug(Context::Top, sub));
                have rb_parent_consistent(sub, root_parent) == 1;
                apply(ctx_consistent_top_frame(sub, root_parent));
                close();
            }
            Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    sub));
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sub, sibling_model),
                    root_parent));
                apply(ctx_consistent_node_children(up_model, identity, grandparent, color,
                    sub, sibling_model, root_parent));
                apply(ctx_consistent_left_frame(identity, grandparent, color, sibling_model,
                    up_model, sub, root_parent));
                close();
            }
            Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                reveal(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    sub));
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sibling_model, sub),
                    root_parent));
                apply(ctx_consistent_node_children(up_model, identity, grandparent, color,
                    sibling_model, sub, root_parent));
                apply(ctx_consistent_right_frame(identity, grandparent, color, sibling_model,
                    up_model, sub, root_parent));
                close();
            }
        }
    }
}

theorem rb_parent_consistent_node_fixes_parent(node: struct rb_node*, parent: struct rb_node*,
                                               color: Color, left: RbTree, right: RbTree,
                                               p: struct rb_node*) {
    requires rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p) == 1;

    ensures parent == p by {
        apply(rb_parent_consistent_node_parent(node, parent, color, left, right, p));
        apply(rb_node_is_same(parent, p));
        close();
    }
}

theorem rb_parent_consistent_same(t: RbTree, a: struct rb_node*, b: struct rb_node*) {
    requires rb_parent_consistent(t, a) == 1;
    requires a == b;

    ensures rb_parent_consistent(t, b) == 1 by {
        let ih = induct(t);
        match t {
            RbTree::Empty => {
                apply(rb_parent_consistent_empty(b));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_parent_consistent_node_left(node, parent, color, left, right, a));
                apply(rb_parent_consistent_node_right(node, parent, color, left, right, a));
                apply(rb_parent_consistent_node_parent(node, parent, color, left, right, a));
                apply(rb_node_is_same(parent, a));
                have parent == b;
                apply(rb_node_is_equal(parent, b));
                apply(rb_parent_consistent_node(node, parent, color, left, right, b));
                close();
            }
        }
    }
}

theorem ctx_consistent_swap(ctx: Context, node: struct rb_node*, parent: struct rb_node*,
                            color: Color, left: RbTree, right: RbTree, other: RbTree,
                            root_parent: struct rb_node*) {
    requires ctx_consistent(ctx, RbTree::Node(node, parent, color, left, right),
        root_parent) == 1;
    requires rb_parent_consistent(other, parent) == 1;

    ensures ctx_consistent(ctx, other, root_parent) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_consistent_top(RbTree::Node(node, parent, color, left, right),
                    root_parent));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right,
                    root_parent));
                have rb_parent_consistent(other, root_parent) == 1;
                apply(ctx_consistent_top_frame(other, root_parent));
                close();
            }
            Context::Left(identity, grandparent, fcolor, sibling_model, up_model) => {
                apply(ctx_consistent_left_focus(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(ctx_consistent_left_sibling(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(ctx_consistent_left_up(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right,
                    identity));
                apply(rb_node_is_reflexive(grandparent));
                have rb_parent_consistent(other, identity) == 1;
                apply(rb_parent_consistent_node(identity, grandparent, fcolor, other,
                    sibling_model, grandparent));
                apply(ih(up_model, identity, grandparent, fcolor,
                    RbTree::Node(node, parent, color, left, right), sibling_model,
                    RbTree::Node(identity, grandparent, fcolor, other, sibling_model),
                    root_parent));
                apply(ctx_consistent_left_frame(identity, grandparent, fcolor, sibling_model,
                    up_model, other, root_parent));
                close();
            }
            Context::Right(identity, grandparent, fcolor, sibling_model, up_model) => {
                apply(ctx_consistent_right_focus(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(ctx_consistent_right_sibling(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(ctx_consistent_right_up(identity, grandparent, fcolor, sibling_model,
                    up_model, RbTree::Node(node, parent, color, left, right), root_parent));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right,
                    identity));
                apply(rb_node_is_reflexive(grandparent));
                have rb_parent_consistent(other, identity) == 1;
                apply(rb_parent_consistent_node(identity, grandparent, fcolor, sibling_model,
                    other, grandparent));
                apply(ih(up_model, identity, grandparent, fcolor, sibling_model,
                    RbTree::Node(node, parent, color, left, right),
                    RbTree::Node(identity, grandparent, fcolor, sibling_model, other),
                    root_parent));
                apply(ctx_consistent_right_frame(identity, grandparent, fcolor, sibling_model,
                    up_model, other, root_parent));
                close();
            }
        }
    }
}

function color_black(color: Color) -> int32 {
    match color {
        Color::Red => 0,
        Color::Black => 1,
    }
}

function frame_black_height(color: Color, bh: Nat) -> Nat {
    match color {
        Color::Red => bh,
        Color::Black => Nat::Succ(bh),
    }
}

function node_color_ok(color: Color, left_color: Color, right_color: Color) -> int32 {
    match color {
        Color::Red =>
            if color_black(left_color) == 1 {
                if color_black(right_color) == 1 {
                    1
                } else {
                    0
                }
            } else {
                0
            },
        Color::Black => 1,
    }
}

theorem color_black_red() {
    ensures color_black(Color::Red) == 0 by {
        reveal(color_black(Color::Red));
        rewrite(color_black(Color::Red), (0 as int32));
        close();
    }
}

theorem color_black_black() {
    ensures color_black(Color::Black) == 1 by {
        reveal(color_black(Color::Black));
        rewrite(color_black(Color::Black), (1 as int32));
        close();
    }
}

theorem frame_black_height_red(bh: Nat) {
    ensures frame_black_height(Color::Red, bh) == bh by {
        reveal(frame_black_height(Color::Red, bh));
        rewrite(frame_black_height(Color::Red, bh), bh);
        close();
    }
}

theorem frame_black_height_black(bh: Nat) {
    ensures frame_black_height(Color::Black, bh) == Nat::Succ(bh) by {
        reveal(frame_black_height(Color::Black, bh));
        rewrite(frame_black_height(Color::Black, bh), Nat::Succ(bh));
        close();
    }
}

theorem rb_root_black_is_color_black(tree: RbTree) {
    ensures rb_root_black(tree) == color_black(rb_color(tree)) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_root_black(RbTree::Empty));
                rewrite(rb_root_black(RbTree::Empty), (1 as int32));
                reveal(rb_color(RbTree::Empty));
                rewrite(rb_color(RbTree::Empty), Color::Black());
                reveal(color_black(Color::Black));
                rewrite(color_black(Color::Black), (1 as int32));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_root_black(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_root_black(RbTree::Node(node, parent, color, left, right)), ((match color { Color::Red() => 0, Color::Black() => 1 }) as int32));
                reveal(rb_color(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_color(RbTree::Node(node, parent, color, left, right)), color);
                reveal(color_black(color));
                rewrite(color_black(color), ((match color { Color::Red() => 0, Color::Black() => 1 }) as int32));
                close();
            }
        }
    }
}

theorem color_black_of_rb_color(tree: RbTree) {
    ensures color_black(rb_color(tree)) == rb_root_black(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_root_black(RbTree::Empty));
                rewrite(rb_root_black(RbTree::Empty), (1 as int32));
                reveal(rb_color(RbTree::Empty));
                rewrite(rb_color(RbTree::Empty), Color::Black());
                reveal(color_black(Color::Black));
                rewrite(color_black(Color::Black), (1 as int32));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                reveal(rb_root_black(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_root_black(RbTree::Node(node, parent, color, left, right)), ((match color { Color::Red() => 0, Color::Black() => 1 }) as int32));
                reveal(rb_color(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_color(RbTree::Node(node, parent, color, left, right)), color);
                reveal(color_black(color));
                rewrite(color_black(color), ((match color { Color::Red() => 0, Color::Black() => 1 }) as int32));
                close();
            }
        }
    }
}

theorem black_height_node_frame(node: struct rb_node*, parent: struct rb_node*, color: Color,
                                left: RbTree, right: RbTree) {
    ensures black_height(RbTree::Node(node, parent, color, left, right))
        == frame_black_height(color, black_height(left)) by {
        reveal(black_height(RbTree::Node(node, parent, color, left, right)));
        rewrite(black_height(RbTree::Node(node, parent, color, left, right)), match color { Color::Red() => black_height(left), Color::Black() => Nat::Succ(black_height(left)) });
        reveal(frame_black_height(color, black_height(left)));
        rewrite(frame_black_height(color, black_height(left)), match color { Color::Red() => black_height(left), Color::Black() => Nat::Succ(black_height(left)) });
        close();
    }
}

theorem rb_color_node(node: struct rb_node*, parent: struct rb_node*, color: Color,
                      left: RbTree, right: RbTree) {
    ensures rb_color(RbTree::Node(node, parent, color, left, right)) == color by {
        reveal(rb_color(RbTree::Node(node, parent, color, left, right)));
        rewrite(rb_color(RbTree::Node(node, parent, color, left, right)), color);
        close();
    }
}

theorem node_color_ok_black(left_color: Color, right_color: Color) {
    ensures node_color_ok(Color::Black, left_color, right_color) == 1 by {
        reveal(node_color_ok(Color::Black, left_color, right_color));
        rewrite(node_color_ok(Color::Black, left_color, right_color), (1 as int32));
        close();
    }
}

theorem node_color_ok_red(left_color: Color, right_color: Color) {
    requires color_black(left_color) == 1;
    requires color_black(right_color) == 1;

    ensures node_color_ok(Color::Red, left_color, right_color) == 1 by {
        reveal(node_color_ok(Color::Red, left_color, right_color));
        rewrite(node_color_ok(Color::Red, left_color, right_color), ((if color_black(left_color) == 1 { (if color_black(right_color) == 1 { 1 } else { 0 }) } else { 0 }) as int32));
        deduce(
            color_black(left_color) == 1,
            color_black(right_color) == 1
        );
    }
}

theorem node_color_ok_red_left(left_color: Color, right_color: Color) {
    requires node_color_ok(Color::Red, left_color, right_color) == 1;

    ensures color_black(left_color) == 1;
}

theorem node_color_ok_red_right(left_color: Color, right_color: Color) {
    requires node_color_ok(Color::Red, left_color, right_color) == 1;

    ensures color_black(right_color) == 1;
}

theorem is_rb_red_node_value(node: struct rb_node*, parent: struct rb_node*,
                             left: RbTree, right: RbTree) {
    requires is_rb(left) == 1;
    requires is_rb(right) == 1;
    requires black_height(left) == black_height(right);
    requires rb_root_black(left) == 1;

    ensures rb_root_black(right)
        == is_rb(RbTree::Node(node, parent, Color::Red, left, right)) by {
        reveal(is_rb(RbTree::Node(node, parent, Color::Red, left, right)));
        rewrite(is_rb(RbTree::Node(node, parent, Color::Red, left, right)), ((if is_rb(left) == 1 { (if is_rb(right) == 1 { (if black_height(left) == black_height(right) { match Color::Red() { Color::Red() => (if rb_root_black(left) == 1 { rb_root_black(right) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        deduce(
            is_rb(left) == 1,
            is_rb(right) == 1,
            black_height(left) == black_height(right),
            rb_root_black(left) == 1
        );
    }
}

theorem is_rb_red_node_right_child_is_black(node: struct rb_node*, parent: struct rb_node*,
                                            left: RbTree, right: RbTree) {
    requires is_rb(RbTree::Node(node, parent, Color::Red, left, right)) == 1;

    ensures rb_root_black(right) == 1 by {
        apply(is_rb_node_left(node, parent, Color::Red, left, right));
        apply(is_rb_node_right(node, parent, Color::Red, left, right));
        apply(is_rb_node_black_heights(node, parent, Color::Red, left, right));
        apply(is_rb_red_node_children_are_black(node, parent, left, right));
        apply(is_rb_red_node_value(node, parent, left, right));
        rewrite(rb_root_black(right), is_rb(RbTree::Node(node, parent, Color::Red, left, right)));
        close();
    }
}

theorem is_rb_node_from_parts(node: struct rb_node*, parent: struct rb_node*, color: Color,
                              left: RbTree, right: RbTree) {
    requires is_rb(left) == 1;
    requires is_rb(right) == 1;
    requires black_height(left) == black_height(right);
    requires node_color_ok(color, rb_color(left), rb_color(right)) == 1;

    ensures is_rb(RbTree::Node(node, parent, color, left, right)) == 1 by {
        let ih = induct(color);
        match color {
            Color::Black => {
                apply(is_rb_black_node(node, parent, left, right));
                close();
            }
            Color::Red => {
                apply(node_color_ok_red_left(rb_color(left), rb_color(right)));
                apply(node_color_ok_red_right(rb_color(left), rb_color(right)));
                apply(rb_root_black_is_color_black(left));
                apply(rb_root_black_is_color_black(right));
                have rb_root_black(left) == 1;
                have rb_root_black(right) == 1;
                apply(is_rb_red_node(node, parent, left, right));
                close();
            }
        }
    }
}

theorem is_rb_node_colors(node: struct rb_node*, parent: struct rb_node*, color: Color,
                          left: RbTree, right: RbTree) {
    requires is_rb(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures node_color_ok(color, rb_color(left), rb_color(right)) == 1 by {
        let ih = induct(color);
        match color {
            Color::Black => {
                apply(node_color_ok_black(rb_color(left), rb_color(right)));
                close();
            }
            Color::Red => {
                apply(is_rb_red_node_children_are_black(node, parent, left, right));
                apply(is_rb_red_node_right_child_is_black(node, parent, left, right));
                apply(color_black_of_rb_color(left));
                apply(color_black_of_rb_color(right));
                have color_black(rb_color(left)) == 1;
                have color_black(rb_color(right)) == 1;
                apply(node_color_ok_red(rb_color(left), rb_color(right)));
                close();
            }
        }
    }
}

theorem is_rb_root_from_parts(tree: RbTree) {
    requires is_rb(tree) == 1;
    requires rb_root_black(tree) == 1;

    ensures is_rb_root(tree) == 1 by {
        reveal(is_rb_root(tree));
        rewrite(is_rb_root(tree), ((if is_rb(tree) == 1 { rb_root_black(tree) } else { 0 }) as int32));
        rewrite(rb_root_black(tree), 1);
        close();
    }
}

function ctx_rb(ctx: Context, bh: Nat, focus_color: Color) -> int32
    decreases ctx
{
    match ctx {
        Context::Top =>
            if color_black(focus_color) == 1 {
                1
            } else {
                0
            },
        Context::Left(identity, grandparent, color, sibling_model, up_model) =>
            if is_rb(sibling_model) == 1 {
                if bh == black_height(sibling_model) {
                    if node_color_ok(color, focus_color, rb_color(sibling_model)) == 1 {
                        ctx_rb(up_model, frame_black_height(color, bh), color)
                    } else {
                        0
                    }
                } else {
                    0
                }
            } else {
                0
            },
        Context::Right(identity, grandparent, color, sibling_model, up_model) =>
            if is_rb(sibling_model) == 1 {
                if black_height(sibling_model) == bh {
                    if node_color_ok(color, rb_color(sibling_model), focus_color) == 1 {
                        ctx_rb(up_model, frame_black_height(color, bh), color)
                    } else {
                        0
                    }
                } else {
                    0
                }
            } else {
                0
            },
    }
}

theorem ctx_rb_top(bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Top, bh, focus_color) == 1;

    ensures color_black(focus_color) == 1;
}

theorem ctx_rb_top_frame(bh: Nat, focus_color: Color) {
    requires color_black(focus_color) == 1;

    ensures ctx_rb(Context::Top, bh, focus_color) == 1 by {
        reveal(ctx_rb(Context::Top, bh, focus_color));
        rewrite(ctx_rb(Context::Top, bh, focus_color), ((if color_black(focus_color) == 1 { 1 } else { 0 }) as int32));
        close();
    }
}

theorem ctx_rb_left_sibling(identity: struct rb_node*, grandparent: struct rb_node*,
                            color: Color, sibling_model: RbTree, up_model: Context,
                            bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures is_rb(sibling_model) == 1;
}

theorem ctx_rb_left_height(identity: struct rb_node*, grandparent: struct rb_node*,
                           color: Color, sibling_model: RbTree, up_model: Context,
                           bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures bh == black_height(sibling_model);
}

theorem ctx_rb_left_colors(identity: struct rb_node*, grandparent: struct rb_node*,
                           color: Color, sibling_model: RbTree, up_model: Context,
                           bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures node_color_ok(color, focus_color, rb_color(sibling_model)) == 1;
}

theorem ctx_rb_left_value(identity: struct rb_node*, grandparent: struct rb_node*,
                          color: Color, sibling_model: RbTree, up_model: Context,
                          bh: Nat, focus_color: Color) {
    requires is_rb(sibling_model) == 1;
    requires bh == black_height(sibling_model);
    requires node_color_ok(color, focus_color, rb_color(sibling_model)) == 1;

    ensures ctx_rb(up_model, frame_black_height(color, bh), color)
        == ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color) by {
        reveal(ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color));
        rewrite(ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color), ((if is_rb(sibling_model) == 1 { (if bh == black_height(sibling_model) { (if node_color_ok(color, focus_color, rb_color(sibling_model)) == 1 { ctx_rb(up_model, frame_black_height(color, bh), color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        deduce(
            is_rb(sibling_model) == 1,
            bh == black_height(sibling_model),
            node_color_ok(color, focus_color, rb_color(sibling_model)) == 1
        );
    }
}

theorem ctx_rb_left_up(identity: struct rb_node*, grandparent: struct rb_node*,
                       color: Color, sibling_model: RbTree, up_model: Context,
                       bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures ctx_rb(up_model, frame_black_height(color, bh), color) == 1 by {
        apply(ctx_rb_left_sibling(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_left_height(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_left_colors(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_left_value(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        rewrite(ctx_rb(up_model, frame_black_height(color, bh), color), ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
                bh, focus_color));
        close();
    }
}

theorem ctx_rb_left_frame(identity: struct rb_node*, grandparent: struct rb_node*,
                          color: Color, sibling_model: RbTree, up_model: Context,
                          bh: Nat, focus_color: Color) {
    requires is_rb(sibling_model) == 1;
    requires bh == black_height(sibling_model);
    requires node_color_ok(color, focus_color, rb_color(sibling_model)) == 1;
    requires ctx_rb(up_model, frame_black_height(color, bh), color) == 1;

    ensures ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1 by {
        reveal(ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color));
        rewrite(ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color), ((if is_rb(sibling_model) == 1 { (if bh == black_height(sibling_model) { (if node_color_ok(color, focus_color, rb_color(sibling_model)) == 1 { ctx_rb(up_model, frame_black_height(color, bh), color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(ctx_rb(up_model, frame_black_height(color, bh), color), 1);
        deduce(
            is_rb(sibling_model) == 1,
            bh == black_height(sibling_model),
            node_color_ok(color, focus_color, rb_color(sibling_model)) == 1
        );
    }
}

theorem ctx_rb_right_sibling(identity: struct rb_node*, grandparent: struct rb_node*,
                             color: Color, sibling_model: RbTree, up_model: Context,
                             bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures is_rb(sibling_model) == 1;
}

theorem ctx_rb_right_height(identity: struct rb_node*, grandparent: struct rb_node*,
                            color: Color, sibling_model: RbTree, up_model: Context,
                            bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures black_height(sibling_model) == bh;
}

theorem ctx_rb_right_colors(identity: struct rb_node*, grandparent: struct rb_node*,
                            color: Color, sibling_model: RbTree, up_model: Context,
                            bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures node_color_ok(color, rb_color(sibling_model), focus_color) == 1;
}

theorem ctx_rb_right_value(identity: struct rb_node*, grandparent: struct rb_node*,
                           color: Color, sibling_model: RbTree, up_model: Context,
                           bh: Nat, focus_color: Color) {
    requires is_rb(sibling_model) == 1;
    requires black_height(sibling_model) == bh;
    requires node_color_ok(color, rb_color(sibling_model), focus_color) == 1;

    ensures ctx_rb(up_model, frame_black_height(color, bh), color)
        == ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color) by {
        reveal(ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color));
        rewrite(ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color), ((if is_rb(sibling_model) == 1 { (if black_height(sibling_model) == bh { (if node_color_ok(color, rb_color(sibling_model), focus_color) == 1 { ctx_rb(up_model, frame_black_height(color, bh), color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        deduce(
            is_rb(sibling_model) == 1,
            black_height(sibling_model) == bh,
            node_color_ok(color, rb_color(sibling_model), focus_color) == 1
        );
    }
}

theorem ctx_rb_right_up(identity: struct rb_node*, grandparent: struct rb_node*,
                        color: Color, sibling_model: RbTree, up_model: Context,
                        bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures ctx_rb(up_model, frame_black_height(color, bh), color) == 1 by {
        apply(ctx_rb_right_sibling(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_right_height(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_right_colors(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_right_value(identity, grandparent, color, sibling_model, up_model,
            bh, focus_color));
        rewrite(ctx_rb(up_model, frame_black_height(color, bh), color), ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
                bh, focus_color));
        close();
    }
}

theorem ctx_rb_right_frame(identity: struct rb_node*, grandparent: struct rb_node*,
                           color: Color, sibling_model: RbTree, up_model: Context,
                           bh: Nat, focus_color: Color) {
    requires is_rb(sibling_model) == 1;
    requires black_height(sibling_model) == bh;
    requires node_color_ok(color, rb_color(sibling_model), focus_color) == 1;
    requires ctx_rb(up_model, frame_black_height(color, bh), color) == 1;

    ensures ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
        bh, focus_color) == 1 by {
        reveal(ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color));
        rewrite(ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
            bh, focus_color), ((if is_rb(sibling_model) == 1 { (if black_height(sibling_model) == bh { (if node_color_ok(color, rb_color(sibling_model), focus_color) == 1 { ctx_rb(up_model, frame_black_height(color, bh), color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(ctx_rb(up_model, frame_black_height(color, bh), color), 1);
        deduce(
            is_rb(sibling_model) == 1,
            black_height(sibling_model) == bh,
            node_color_ok(color, rb_color(sibling_model), focus_color) == 1
        );
    }
}

// A valid context fragment ending at a subtree boundary, not the tree root.
// The boundary can be red. Only the outer ctx_rb imposes root blackness.
function ctx_rb_between(ctx: Context, bh: Nat, focus_color: Color,
                       boundary_bh: Nat, boundary_color: Color) -> int32
    decreases ctx
{
    match ctx {
        Context::Top =>
            if bh == boundary_bh {
                if focus_color == boundary_color { 1 } else { 0 }
            } else { 0 },
        Context::Left(id, parent, color, sibling, up) =>
            if is_rb(sibling) == 1 {
                if bh == black_height(sibling) {
                    if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                        ctx_rb_between(up, frame_black_height(color, bh), color,
                            boundary_bh, boundary_color)
                    } else { 0 }
                } else { 0 }
            } else { 0 },
        Context::Right(id, parent, color, sibling, up) =>
            if is_rb(sibling) == 1 {
                if black_height(sibling) == bh {
                    if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                        ctx_rb_between(up, frame_black_height(color, bh), color,
                            boundary_bh, boundary_color)
                    } else { 0 }
                } else { 0 }
            } else { 0 },
    }
}

theorem ctx_rb_between_top(bh: Nat, color: Color) {
    ensures ctx_rb_between(Context::Top, bh, color, bh, color) == 1 by {
        reveal(ctx_rb_between(Context::Top, bh, color, bh, color));
        rewrite(ctx_rb_between(Context::Top, bh, color, bh, color), ((if bh == bh { (if color == color { 1 } else { 0 }) } else { 0 }) as int32));
        close();
    }
}

theorem ctx_rb_between_left_frame(id: struct rb_node*, parent: struct rb_node*,
        color: Color, sibling: RbTree, up: Context, bh: Nat, focus_color: Color,
        boundary_bh: Nat, boundary_color: Color) {
    requires is_rb(sibling) == 1;
    requires bh == black_height(sibling);
    requires node_color_ok(color, focus_color, rb_color(sibling)) == 1;
    requires ctx_rb_between(up, frame_black_height(color, bh), color,
        boundary_bh, boundary_color) == 1;

    ensures ctx_rb_between(Context::Left(id, parent, color, sibling, up),
        bh, focus_color, boundary_bh, boundary_color) == 1 by {
        reveal(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
            bh, focus_color, boundary_bh, boundary_color));
        rewrite(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
            bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if bh == black_height(sibling) { (if node_color_ok(color, focus_color, rb_color(sibling)) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(ctx_rb_between(up, frame_black_height(color, bh), color,
            boundary_bh, boundary_color), 1);
        deduce( is_rb(sibling) == 1, bh == black_height(sibling),
            node_color_ok(color, focus_color, rb_color(sibling)) == 1 );
    }
}

theorem ctx_rb_between_right_frame(id: struct rb_node*, parent: struct rb_node*,
        color: Color, sibling: RbTree, up: Context, bh: Nat, focus_color: Color,
        boundary_bh: Nat, boundary_color: Color) {
    requires is_rb(sibling) == 1;
    requires black_height(sibling) == bh;
    requires node_color_ok(color, rb_color(sibling), focus_color) == 1;
    requires ctx_rb_between(up, frame_black_height(color, bh), color,
        boundary_bh, boundary_color) == 1;

    ensures ctx_rb_between(Context::Right(id, parent, color, sibling, up),
        bh, focus_color, boundary_bh, boundary_color) == 1 by {
        reveal(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
            bh, focus_color, boundary_bh, boundary_color));
        rewrite(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
            bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if black_height(sibling) == bh { (if node_color_ok(color, rb_color(sibling), focus_color) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        rewrite(ctx_rb_between(up, frame_black_height(color, bh), color,
            boundary_bh, boundary_color), 1);
        deduce( is_rb(sibling) == 1, black_height(sibling) == bh,
            node_color_ok(color, rb_color(sibling), focus_color) == 1 );
    }
}

theorem ctx_rb_concat(inner: Context, outer: Context, bh: Nat, focus_color: Color,
                      boundary_bh: Nat, boundary_color: Color) {
    requires ctx_rb_between(inner, bh, focus_color, boundary_bh, boundary_color) == 1;
    requires ctx_rb(outer, boundary_bh, boundary_color) == 1;

    ensures ctx_rb(ctx_concat(inner, outer), bh, focus_color) == 1 by {
        let ih = induct(inner);
        match inner {
            Context::Top => {
                if bh == boundary_bh {
                    if focus_color == boundary_color {
                        reveal(ctx_concat(Context::Top, outer));
                        rewrite(ctx_concat(Context::Top, outer), outer);
                        rewrite(bh, boundary_bh);
                        rewrite(focus_color, boundary_color);
                        close();
                    } else {
                        have ctx_rb_between(Context::Top, bh, focus_color,
                            boundary_bh, boundary_color) != 1 by {
                            reveal(ctx_rb_between(Context::Top, bh, focus_color,
                                boundary_bh, boundary_color));
                            rewrite(ctx_rb_between(Context::Top, bh, focus_color,
                                boundary_bh, boundary_color), ((if bh == boundary_bh { (if focus_color == boundary_color { 1 } else { 0 }) } else { 0 }) as int32));
                            rewrite(bh, boundary_bh);
                            have (if focus_color == boundary_color { 1 } else { 0 }) == 0 by close();
                            rewrite((if focus_color == boundary_color { 1 } else { 0 }), 0);
                            close();
                        }
                        close();
                    }
                } else {
                    have ctx_rb_between(Context::Top, bh, focus_color,
                        boundary_bh, boundary_color) != 1 by {
                        reveal(ctx_rb_between(Context::Top, bh, focus_color,
                            boundary_bh, boundary_color));
                        rewrite(ctx_rb_between(Context::Top, bh, focus_color,
                            boundary_bh, boundary_color), ((if bh == boundary_bh { (if focus_color == boundary_color { 1 } else { 0 }) } else { 0 }) as int32));
                        have (if bh == boundary_bh {
                            if focus_color == boundary_color { 1 } else { 0 }
                        } else { 0 }) == 0 by close();
                        rewrite((if bh == boundary_bh {
                            if focus_color == boundary_color { 1 } else { 0 }
                        } else { 0 }), 0);
                        close();
                    }
                    close();
                }
            }
            Context::Left(id, parent, color, sibling, up) => {
                if is_rb(sibling) == 1 {
                    if bh == black_height(sibling) {
                        if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                            have ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color)
                                == ctx_rb_between(up, frame_black_height(color, bh), color,
                                    boundary_bh, boundary_color) by {
                                reveal(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color));
                                rewrite(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if bh == black_height(sibling) { (if node_color_ok(color, focus_color, rb_color(sibling)) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                                have (if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }) == ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) by close();
                                rewrite((if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }), ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color));
                                have (if bh == black_height(sibling) {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }) == ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) by close();
                                rewrite((if bh == black_height(sibling) {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }), ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color));
                                have (if is_rb(sibling) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }) == ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) by close();
                                rewrite((if is_rb(sibling) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }), ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color));
                                close();
                            }
                            have ctx_rb_between(up, frame_black_height(color, bh), color,
                                boundary_bh, boundary_color) == 1 by {
                                rewrite(ctx_rb_between(up, frame_black_height(color, bh), color,
                                    boundary_bh, boundary_color), ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                        bh, focus_color, boundary_bh, boundary_color));
                                close();
                            }
                            apply(ih(up, outer, frame_black_height(color, bh), color,
                                boundary_bh, boundary_color));
                            apply(ctx_rb_left_frame(id, parent, color, sibling,
                                ctx_concat(up, outer), bh, focus_color));
                            reveal(ctx_concat(Context::Left(id, parent, color, sibling, up), outer));
                            rewrite(ctx_concat(Context::Left(id, parent, color, sibling, up), outer), Context::Left(id, parent, color, sibling, ctx_concat(up, outer)));
                            close();
                        } else {
                            have ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                bh, focus_color, boundary_bh, boundary_color) != 1 by {
                                reveal(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color));
                                rewrite(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if bh == black_height(sibling) { (if node_color_ok(color, focus_color, rb_color(sibling)) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                                rewrite(is_rb(sibling), 1);
                                rewrite(black_height(sibling), bh);
                                have (if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }) == 0 by close();
                                rewrite((if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }), 0);
                                close();
                            }
                            close();
                        }
                    } else {
                        have ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                            bh, focus_color, boundary_bh, boundary_color) != 1 by {
                            reveal(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                bh, focus_color, boundary_bh, boundary_color));
                            rewrite(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                                bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if bh == black_height(sibling) { (if node_color_ok(color, focus_color, rb_color(sibling)) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                            rewrite(is_rb(sibling), 1);
                            have (if bh == black_height(sibling) {
                                if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }) == 0 by close();
                            rewrite((if bh == black_height(sibling) {
                                if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }), 0);
                            close();
                        }
                        close();
                    }
                } else {
                    have ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                        bh, focus_color, boundary_bh, boundary_color) != 1 by {
                        reveal(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                            bh, focus_color, boundary_bh, boundary_color));
                        rewrite(ctx_rb_between(Context::Left(id, parent, color, sibling, up),
                            bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if bh == black_height(sibling) { (if node_color_ok(color, focus_color, rb_color(sibling)) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                        have (if is_rb(sibling) == 1 {
                            if bh == black_height(sibling) {
                                if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }
                        } else { 0 }) == 0 by close();
                        rewrite((if is_rb(sibling) == 1 {
                            if bh == black_height(sibling) {
                                if node_color_ok(color, focus_color, rb_color(sibling)) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }
                        } else { 0 }), 0);
                        close();
                    }
                    close();
                }
            }
            Context::Right(id, parent, color, sibling, up) => {
                if is_rb(sibling) == 1 {
                    if black_height(sibling) == bh {
                        if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                            have ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color)
                                == ctx_rb_between(up, frame_black_height(color, bh), color,
                                    boundary_bh, boundary_color) by {
                                reveal(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color));
                                rewrite(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if black_height(sibling) == bh { (if node_color_ok(color, rb_color(sibling), focus_color) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                                have (if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }) == ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) by close();
                                rewrite((if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }), ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color));
                                have (if black_height(sibling) == bh {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }) == ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) by close();
                                rewrite((if black_height(sibling) == bh {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }), ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color));
                                have (if is_rb(sibling) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }) == ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) by close();
                                rewrite((if is_rb(sibling) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color)
                                } else { 0 }), ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color));
                                close();
                            }
                            have ctx_rb_between(up, frame_black_height(color, bh), color,
                                boundary_bh, boundary_color) == 1 by {
                                rewrite(ctx_rb_between(up, frame_black_height(color, bh), color,
                                    boundary_bh, boundary_color), ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                        bh, focus_color, boundary_bh, boundary_color));
                                close();
                            }
                            apply(ih(up, outer, frame_black_height(color, bh), color,
                                boundary_bh, boundary_color));
                            apply(ctx_rb_right_frame(id, parent, color, sibling,
                                ctx_concat(up, outer), bh, focus_color));
                            reveal(ctx_concat(Context::Right(id, parent, color, sibling, up), outer));
                            rewrite(ctx_concat(Context::Right(id, parent, color, sibling, up), outer), Context::Right(id, parent, color, sibling, ctx_concat(up, outer)));
                            close();
                        } else {
                            have ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                bh, focus_color, boundary_bh, boundary_color) != 1 by {
                                reveal(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color));
                                rewrite(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                    bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if black_height(sibling) == bh { (if node_color_ok(color, rb_color(sibling), focus_color) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                                rewrite(is_rb(sibling), 1);
                                rewrite(black_height(sibling), bh);
                                have (if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }) == 0 by close();
                                rewrite((if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }), 0);
                                close();
                            }
                            close();
                        }
                    } else {
                        have ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                            bh, focus_color, boundary_bh, boundary_color) != 1 by {
                            reveal(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                bh, focus_color, boundary_bh, boundary_color));
                            rewrite(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                                bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if black_height(sibling) == bh { (if node_color_ok(color, rb_color(sibling), focus_color) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                            rewrite(is_rb(sibling), 1);
                            have (if black_height(sibling) == bh {
                                if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }) == 0 by close();
                            rewrite((if black_height(sibling) == bh {
                                if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }), 0);
                            close();
                        }
                        close();
                    }
                } else {
                    have ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                        bh, focus_color, boundary_bh, boundary_color) != 1 by {
                        reveal(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                            bh, focus_color, boundary_bh, boundary_color));
                        rewrite(ctx_rb_between(Context::Right(id, parent, color, sibling, up),
                            bh, focus_color, boundary_bh, boundary_color), ((if is_rb(sibling) == 1 { (if black_height(sibling) == bh { (if node_color_ok(color, rb_color(sibling), focus_color) == 1 { ctx_rb_between(up, frame_black_height(color, bh), color, boundary_bh, boundary_color) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                        have (if is_rb(sibling) == 1 {
                            if black_height(sibling) == bh {
                                if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }
                        } else { 0 }) == 0 by close();
                        rewrite((if is_rb(sibling) == 1 {
                            if black_height(sibling) == bh {
                                if node_color_ok(color, rb_color(sibling), focus_color) == 1 {
                                    ctx_rb_between(up, frame_black_height(color, bh), color,
                                        boundary_bh, boundary_color)
                                } else { 0 }
                            } else { 0 }
                        } else { 0 }), 0);
                        close();
                    }
                    close();
                }
            }
        }
    }
}

theorem ctx_consistent_concat(inner: Context, outer: Context, sub: RbTree,
                              root_parent: struct rb_node*) {
    requires ctx_consistent(outer, plug(inner, sub), root_parent) == 1;

    ensures ctx_consistent(ctx_concat(inner, outer), sub, root_parent) == 1 by {
        apply(plug_parent_consistent_transport(outer, plug(inner, sub), root_parent));
        apply(plug_ctx_concat(inner, outer, sub));
        have rb_parent_consistent(plug(ctx_concat(inner, outer), sub), root_parent) == 1;
        apply(plug_parent_consistent_ctx(ctx_concat(inner, outer), sub, root_parent));
        close();
    }
}

theorem plug_rb_from_ctx_rb(ctx: Context, sub: RbTree) {
    requires is_rb(sub) == 1;
    requires ctx_rb(ctx, black_height(sub), rb_color(sub)) == 1;

    ensures is_rb_root(plug(ctx, sub)) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_rb_top(black_height(sub), rb_color(sub)));
                apply(rb_root_black_is_color_black(sub));
                have rb_root_black(sub) == 1;
                apply(is_rb_root_from_parts(sub));
                reveal(plug(Context::Top, sub));
                rewrite(plug(Context::Top, sub), sub);
                close();
            }
            Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_rb_left_sibling(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(ctx_rb_left_height(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(ctx_rb_left_colors(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(ctx_rb_left_up(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(is_rb_node_from_parts(identity, grandparent, color, sub, sibling_model));
                apply(black_height_node_frame(identity, grandparent, color, sub, sibling_model));
                apply(rb_color_node(identity, grandparent, color, sub, sibling_model));
                have ctx_rb(up_model,
                        black_height(RbTree::Node(identity, grandparent, color, sub,
                            sibling_model)),
                        rb_color(RbTree::Node(identity, grandparent, color, sub,
                            sibling_model))) == 1 by {
                    rewrite(black_height(RbTree::Node(identity, grandparent, color, sub,
                        sibling_model)), frame_black_height(color, black_height(sub)));
                    rewrite(rb_color(RbTree::Node(identity, grandparent, color, sub,
                        sibling_model)), color);
                    close();
                }
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sub, sibling_model)));
                reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    sub));
                rewrite(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    sub), plug(up_model, RbTree::Node(identity, grandparent, color, sub, sibling_model)));
                close();
            }
            Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_rb_right_sibling(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(ctx_rb_right_height(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(ctx_rb_right_colors(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(ctx_rb_right_up(identity, grandparent, color, sibling_model, up_model,
                    black_height(sub), rb_color(sub)));
                apply(is_rb_node_from_parts(identity, grandparent, color, sibling_model, sub));
                apply(black_height_node_frame(identity, grandparent, color, sibling_model, sub));
                apply(rb_color_node(identity, grandparent, color, sibling_model, sub));
                have ctx_rb(up_model,
                        black_height(RbTree::Node(identity, grandparent, color, sibling_model,
                            sub)),
                        rb_color(RbTree::Node(identity, grandparent, color, sibling_model,
                            sub))) == 1 by {
                    rewrite(rb_color(RbTree::Node(identity, grandparent, color, sibling_model,
                        sub)), color);
                    rewrite(black_height(RbTree::Node(identity, grandparent, color,
                        sibling_model, sub)), frame_black_height(color, black_height(sibling_model)));
                    rewrite(black_height(sibling_model), black_height(sub));
                    close();
                }
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sibling_model, sub)));
                reveal(plug(Context::Right(identity, grandparent, color, sibling_model,
                    up_model), sub));
                rewrite(plug(Context::Right(identity, grandparent, color, sibling_model,
                    up_model), sub), plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, sub)));
                close();
            }
        }
    }
}

theorem is_rb_root_is_rb(tree: RbTree) {
    requires is_rb_root(tree) == 1;

    ensures is_rb(tree) == 1;
}

theorem is_rb_root_value(tree: RbTree) {
    requires is_rb(tree) == 1;

    ensures rb_root_black(tree) == is_rb_root(tree) by {
        reveal(is_rb_root(tree));
        rewrite(is_rb_root(tree), ((if is_rb(tree) == 1 { rb_root_black(tree) } else { 0 }) as int32));
        close();
    }
}

theorem is_rb_root_root_black(tree: RbTree) {
    requires is_rb_root(tree) == 1;

    ensures rb_root_black(tree) == 1 by {
        apply(is_rb_root_is_rb(tree));
        apply(is_rb_root_value(tree));
        rewrite(rb_root_black(tree), is_rb_root(tree));
        close();
    }
}

theorem node_color_ok_weaken_left(color: Color, left_color: Color, right_color: Color) {
    requires node_color_ok(color, left_color, right_color) == 1;

    ensures node_color_ok(color, Color::Black, right_color) == 1 by {
        let ih = induct(color);
        match color {
            Color::Black => {
                apply(node_color_ok_black(Color::Black, right_color));
                close();
            }
            Color::Red => {
                apply(node_color_ok_red_right(left_color, right_color));
                apply(color_black_black());
                apply(node_color_ok_red(Color::Black, right_color));
                close();
            }
        }
    }
}

theorem node_color_ok_weaken_right(color: Color, left_color: Color, right_color: Color) {
    requires node_color_ok(color, left_color, right_color) == 1;

    ensures node_color_ok(color, left_color, Color::Black) == 1 by {
        let ih = induct(color);
        match color {
            Color::Black => {
                apply(node_color_ok_black(left_color, Color::Black));
                close();
            }
            Color::Red => {
                apply(node_color_ok_red_left(left_color, right_color));
                apply(color_black_black());
                apply(node_color_ok_red(left_color, Color::Black));
                close();
            }
        }
    }
}

function ctx_almost_rb_insert(ctx: Context, bh: Nat) -> int32 {
    ctx_rb(ctx, bh, Color::Black)
}

theorem ctx_almost_rb_insert_unfolds(ctx: Context, bh: Nat) {
    ensures ctx_almost_rb_insert(ctx, bh) == ctx_rb(ctx, bh, Color::Black) by {
        reveal(ctx_almost_rb_insert(ctx, bh));
        rewrite(ctx_almost_rb_insert(ctx, bh), (ctx_rb(ctx, bh, Color::Black()) as int32));
        close();
    }
}

theorem ctx_almost_rb_insert_folds(ctx: Context, bh: Nat) {
    ensures ctx_rb(ctx, bh, Color::Black) == ctx_almost_rb_insert(ctx, bh) by {
        reveal(ctx_almost_rb_insert(ctx, bh));
        rewrite(ctx_almost_rb_insert(ctx, bh), (ctx_rb(ctx, bh, Color::Black()) as int32));
        close();
    }
}

theorem ctx_almost_rb_insert_holds(ctx: Context, bh: Nat) {
    requires ctx_rb(ctx, bh, Color::Black) == 1;

    ensures ctx_almost_rb_insert(ctx, bh) == 1 by {
        apply(ctx_almost_rb_insert_unfolds(ctx, bh));
        rewrite(ctx_almost_rb_insert(ctx, bh), ctx_rb(ctx, bh, Color::Black));
        close();
    }
}

theorem ctx_almost_rb_insert_black_focus(ctx: Context, bh: Nat) {
    requires ctx_almost_rb_insert(ctx, bh) == 1;

    ensures ctx_rb(ctx, bh, Color::Black) == 1 by {
        apply(ctx_almost_rb_insert_folds(ctx, bh));
        rewrite(ctx_rb(ctx, bh, Color::Black), ctx_almost_rb_insert(ctx, bh));
        close();
    }
}

theorem ctx_rb_weaken_to_almost(ctx: Context, bh: Nat, focus_color: Color) {
    requires ctx_rb(ctx, bh, focus_color) == 1;

    ensures ctx_almost_rb_insert(ctx, bh) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(color_black_black());
                apply(ctx_rb_top_frame(bh, Color::Black));
                apply(ctx_almost_rb_insert_holds(Context::Top, bh));
                close();
            }
            Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_rb_left_sibling(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(ctx_rb_left_height(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(ctx_rb_left_colors(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(ctx_rb_left_up(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(node_color_ok_weaken_left(color, focus_color, rb_color(sibling_model)));
                apply(ctx_rb_left_frame(identity, grandparent, color, sibling_model, up_model,
                    bh, Color::Black));
                apply(ctx_almost_rb_insert_holds(
                    Context::Left(identity, grandparent, color, sibling_model, up_model), bh));
                close();
            }
            Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_rb_right_sibling(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(ctx_rb_right_height(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(ctx_rb_right_colors(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(ctx_rb_right_up(identity, grandparent, color, sibling_model, up_model,
                    bh, focus_color));
                apply(node_color_ok_weaken_right(color, rb_color(sibling_model), focus_color));
                apply(ctx_rb_right_frame(identity, grandparent, color, sibling_model, up_model,
                    bh, Color::Black));
                apply(ctx_almost_rb_insert_holds(
                    Context::Right(identity, grandparent, color, sibling_model, up_model), bh));
                close();
            }
        }
    }
}

theorem ctx_rb_left_red_up(identity: struct rb_node*, grandparent: struct rb_node*,
                           sibling_model: RbTree, up_model: Context,
                           bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Left(identity, grandparent, Color::Red, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures ctx_rb(up_model, bh, Color::Red) == 1 by {
        apply(ctx_rb_left_sibling(identity, grandparent, Color::Red, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_left_height(identity, grandparent, Color::Red, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_left_colors(identity, grandparent, Color::Red, sibling_model, up_model,
            bh, focus_color));
        have ctx_rb(up_model, bh, Color::Red)
            == ctx_rb(Context::Left(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color) by {
            reveal(ctx_rb(
                Context::Left(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color));
            rewrite(ctx_rb(
                Context::Left(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color), ((if is_rb(sibling_model) == 1 { (if bh == black_height(sibling_model) { (if node_color_ok(Color::Red(), focus_color, rb_color(sibling_model)) == 1 { ctx_rb(up_model, frame_black_height(Color::Red(), bh), Color::Red()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(frame_black_height(Color::Red, bh));
            rewrite(frame_black_height(Color::Red, bh), bh);
            deduce(
                is_rb(sibling_model) == 1,
                bh == black_height(sibling_model),
                node_color_ok(Color::Red, focus_color, rb_color(sibling_model)) == 1
            );
        }
        rewrite(ctx_rb(up_model, bh, Color::Red), ctx_rb(Context::Left(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color));
        close();
    }
}

theorem ctx_rb_left_black_up(identity: struct rb_node*, grandparent: struct rb_node*,
                             sibling_model: RbTree, up_model: Context,
                             bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Left(identity, grandparent, Color::Black, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures ctx_rb(up_model, Nat::Succ(bh), Color::Black) == 1 by {
        apply(ctx_rb_left_sibling(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_left_height(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_left_colors(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        have ctx_rb(up_model, Nat::Succ(bh), Color::Black)
            == ctx_rb(Context::Left(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color) by {
            reveal(ctx_rb(
                Context::Left(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color));
            rewrite(ctx_rb(
                Context::Left(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color), ((if is_rb(sibling_model) == 1 { (if bh == black_height(sibling_model) { (if node_color_ok(Color::Black(), focus_color, rb_color(sibling_model)) == 1 { ctx_rb(up_model, frame_black_height(Color::Black(), bh), Color::Black()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(frame_black_height(Color::Black, bh));
            rewrite(frame_black_height(Color::Black, bh), Nat::Succ(bh));
            deduce(
                is_rb(sibling_model) == 1,
                bh == black_height(sibling_model),
                node_color_ok(Color::Black, focus_color, rb_color(sibling_model)) == 1
            );
        }
        rewrite(ctx_rb(up_model, Nat::Succ(bh), Color::Black), ctx_rb(Context::Left(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color));
        close();
    }
}

theorem ctx_rb_right_red_up(identity: struct rb_node*, grandparent: struct rb_node*,
                            sibling_model: RbTree, up_model: Context,
                            bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Right(identity, grandparent, Color::Red, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures ctx_rb(up_model, bh, Color::Red) == 1 by {
        apply(ctx_rb_right_sibling(identity, grandparent, Color::Red, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_right_height(identity, grandparent, Color::Red, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_right_colors(identity, grandparent, Color::Red, sibling_model, up_model,
            bh, focus_color));
        have ctx_rb(up_model, bh, Color::Red)
            == ctx_rb(Context::Right(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color) by {
            reveal(ctx_rb(
                Context::Right(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color));
            rewrite(ctx_rb(
                Context::Right(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color), ((if is_rb(sibling_model) == 1 { (if black_height(sibling_model) == bh { (if node_color_ok(Color::Red(), rb_color(sibling_model), focus_color) == 1 { ctx_rb(up_model, frame_black_height(Color::Red(), bh), Color::Red()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(frame_black_height(Color::Red, bh));
            rewrite(frame_black_height(Color::Red, bh), bh);
            deduce(
                is_rb(sibling_model) == 1,
                black_height(sibling_model) == bh,
                node_color_ok(Color::Red, rb_color(sibling_model), focus_color) == 1
            );
        }
        rewrite(ctx_rb(up_model, bh, Color::Red), ctx_rb(Context::Right(identity, grandparent, Color::Red, sibling_model, up_model),
                bh, focus_color));
        close();
    }
}

theorem ctx_rb_right_black_up(identity: struct rb_node*, grandparent: struct rb_node*,
                              sibling_model: RbTree, up_model: Context,
                              bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Right(identity, grandparent, Color::Black, sibling_model, up_model),
        bh, focus_color) == 1;

    ensures ctx_rb(up_model, Nat::Succ(bh), Color::Black) == 1 by {
        apply(ctx_rb_right_sibling(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_right_height(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        apply(ctx_rb_right_colors(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        have ctx_rb(up_model, Nat::Succ(bh), Color::Black)
            == ctx_rb(
                Context::Right(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color) by {
            reveal(ctx_rb(
                Context::Right(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color));
            rewrite(ctx_rb(
                Context::Right(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color), ((if is_rb(sibling_model) == 1 { (if black_height(sibling_model) == bh { (if node_color_ok(Color::Black(), rb_color(sibling_model), focus_color) == 1 { ctx_rb(up_model, frame_black_height(Color::Black(), bh), Color::Black()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(frame_black_height(Color::Black, bh));
            rewrite(frame_black_height(Color::Black, bh), Nat::Succ(bh));
            deduce(
                is_rb(sibling_model) == 1,
                black_height(sibling_model) == bh,
                node_color_ok(Color::Black, rb_color(sibling_model), focus_color) == 1
            );
        }
        rewrite(ctx_rb(up_model, Nat::Succ(bh), Color::Black), ctx_rb(
                Context::Right(identity, grandparent, Color::Black, sibling_model, up_model),
                bh, focus_color));
        close();
    }
}

theorem ctx_black_frame_left_restores(identity: struct rb_node*, grandparent: struct rb_node*,
                                      sibling_model: RbTree, up_model: Context,
                                      bh: Nat, focus_color: Color) {
    requires ctx_almost_rb_insert(
        Context::Left(identity, grandparent, Color::Black, sibling_model, up_model), bh) == 1;

    ensures ctx_rb(Context::Left(identity, grandparent, Color::Black, sibling_model, up_model),
        bh, focus_color) == 1 by {
        apply(ctx_almost_rb_insert_black_focus(
            Context::Left(identity, grandparent, Color::Black, sibling_model, up_model), bh));
        apply(ctx_rb_left_sibling(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, Color::Black));
        apply(ctx_rb_left_height(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, Color::Black));
        apply(ctx_rb_left_up(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, Color::Black));
        apply(node_color_ok_black(focus_color, rb_color(sibling_model)));
        apply(ctx_rb_left_frame(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        close();
    }
}

theorem ctx_black_frame_right_restores(identity: struct rb_node*, grandparent: struct rb_node*,
                                       sibling_model: RbTree, up_model: Context,
                                       bh: Nat, focus_color: Color) {
    requires ctx_almost_rb_insert(
        Context::Right(identity, grandparent, Color::Black, sibling_model, up_model), bh) == 1;

    ensures ctx_rb(Context::Right(identity, grandparent, Color::Black, sibling_model, up_model),
        bh, focus_color) == 1 by {
        apply(ctx_almost_rb_insert_black_focus(
            Context::Right(identity, grandparent, Color::Black, sibling_model, up_model), bh));
        apply(ctx_rb_right_sibling(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, Color::Black));
        apply(ctx_rb_right_height(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, Color::Black));
        apply(ctx_rb_right_up(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, Color::Black));
        apply(node_color_ok_black(rb_color(sibling_model), focus_color));
        apply(ctx_rb_right_frame(identity, grandparent, Color::Black, sibling_model, up_model,
            bh, focus_color));
        close();
    }
}

theorem ctx_insert_black_parent_exit(ctx: Context, sub: RbTree) {
    requires is_rb(sub) == 1;
    requires ctx_rb(ctx, black_height(sub), rb_color(sub)) == 1;

    ensures is_rb_root(plug(ctx, sub)) == 1 by {
        apply(plug_rb_from_ctx_rb(ctx, sub));
        close();
    }
}

theorem ctx_insert_root_exit(sub: RbTree) {
    requires is_rb(sub) == 1;

    ensures is_rb_root(plug(Context::Top, rb_recolor(sub, Color::Black))) == 1 by {
        apply(is_rb_is_almost_rb_insert(sub));
        apply(rb_blacken_root_restores_rb(sub));
        reveal(plug(Context::Top, rb_recolor(sub, Color::Black)));
        rewrite(plug(Context::Top, rb_recolor(sub, Color::Black)), rb_recolor(sub, Color::Black()));
        close();
    }
}

theorem node_color_ok_red_focus_is_black(color: Color, right_color: Color) {
    requires node_color_ok(color, Color::Red, right_color) == 1;

    ensures color == Color::Black by {
        let ih = induct(color);
        match color {
            Color::Black => {
                close();
            }
            Color::Red => {
                apply(node_color_ok_red_left(Color::Red, right_color));
                apply(color_black_red());
                have color_black(Color::Red) != 1;
                close();
            }
        }
    }
}

theorem nat_eq_symmetric(x: Nat, y: Nat) {
    requires x == y;

    ensures y == x by {
        rewrite(x, y);
        close();
    }
}

theorem nat_eq_transitive(x: Nat, y: Nat, z: Nat) {
    requires x == y;
    requires y == z;

    ensures x == z by {
        rewrite(x, y);
        close();
    }
}

theorem ctx_insert_cursor_left_parent(parent: struct rb_node*, grandparent: struct rb_node*,
                                      sub: RbTree, sibling_model: RbTree, up_g: Context) {
    requires is_rb(sub) == 1;
    requires ctx_rb(Context::Left(parent, grandparent, Color::Red, sibling_model, up_g),
        black_height(sub), Color::Black) == 1;

    ensures almost_rb_insert(
        RbTree::Node(parent, grandparent, Color::Red, sub, sibling_model)) == 1 by {
        apply(ctx_rb_left_sibling(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        apply(ctx_rb_left_height(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        apply(almost_rb_insert_node(parent, grandparent, Color::Red, sub, sibling_model));
        close();
    }

    ensures rb_root_black(sibling_model) == 1 by {
        apply(ctx_rb_left_colors(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        apply(node_color_ok_red_right(Color::Black, rb_color(sibling_model)));
        apply(rb_root_black_is_color_black(sibling_model));
        rewrite(rb_root_black(sibling_model), color_black(rb_color(sibling_model)));
        close();
    }

    ensures black_height(RbTree::Node(parent, grandparent, Color::Red, sub, sibling_model))
        == black_height(sub) by {
        apply(black_height_red_node(parent, grandparent, sub, sibling_model));
        close();
    }

    ensures ctx_rb(up_g, black_height(sub), Color::Red) == 1 by {
        apply(ctx_rb_left_red_up(parent, grandparent, sibling_model, up_g,
            black_height(sub), Color::Black));
        close();
    }
}

theorem ctx_insert_cursor_right_parent(parent: struct rb_node*, grandparent: struct rb_node*,
                                       sub: RbTree, sibling_model: RbTree, up_g: Context) {
    requires is_rb(sub) == 1;
    requires ctx_rb(Context::Right(parent, grandparent, Color::Red, sibling_model, up_g),
        black_height(sub), Color::Black) == 1;

    ensures almost_rb_insert(
        RbTree::Node(parent, grandparent, Color::Red, sibling_model, sub)) == 1 by {
        apply(ctx_rb_right_sibling(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        apply(ctx_rb_right_height(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        apply(almost_rb_insert_node(parent, grandparent, Color::Red, sibling_model, sub));
        close();
    }

    ensures rb_root_black(sibling_model) == 1 by {
        apply(ctx_rb_right_colors(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        apply(node_color_ok_red_left(rb_color(sibling_model), Color::Black));
        apply(rb_root_black_is_color_black(sibling_model));
        rewrite(rb_root_black(sibling_model), color_black(rb_color(sibling_model)));
        close();
    }

    ensures black_height(sibling_model) == black_height(sub) by {
        apply(ctx_rb_right_height(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        close();
    }

    ensures black_height(RbTree::Node(parent, grandparent, Color::Red, sibling_model, sub))
        == black_height(sub) by {
        apply(black_height_red_node(parent, grandparent, sibling_model, sub));
        apply(ctx_rb_right_height(parent, grandparent, Color::Red, sibling_model, up_g,
            black_height(sub), Color::Black));
        rewrite(black_height(RbTree::Node(parent, grandparent, Color::Red, sibling_model, sub)), black_height(sibling_model));
        close();
    }

    ensures ctx_rb(up_g, black_height(sub), Color::Red) == 1 by {
        apply(ctx_rb_right_red_up(parent, grandparent, sibling_model, up_g,
            black_height(sub), Color::Black));
        close();
    }
}

theorem rb_insert_fix_recolor_shape(grandparent: struct rb_node*, above: struct rb_node*,
                                    left_node: struct rb_node*, right_node: struct rb_node*,
                                    ll: RbTree, lr: RbTree, rl: RbTree, rr: RbTree) {
    ensures rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Red, rl, rr)))
        == RbTree::Node(grandparent, above, Color::Red,
            RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Black, rl, rr)) by {
        reveal(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Red, rl, rr))));
        rewrite(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Red, rl, rr))), rb_recolor(rb_recolor_left(rb_recolor_right(RbTree::Node(grandparent, above, Color::Black(), RbTree::Node(left_node, grandparent, Color::Red(), ll, lr), RbTree::Node(right_node, grandparent, Color::Red(), rl, rr)), Color::Black()), Color::Black()), Color::Red()));
        reveal(rb_recolor_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Red, rl, rr)), Color::Black));
        rewrite(rb_recolor_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Red, rl, rr)), Color::Black), RbTree::Node(grandparent, above, Color::Black(), RbTree::Node(left_node, grandparent, Color::Red(), ll, lr), rb_recolor(RbTree::Node(right_node, grandparent, Color::Red(), rl, rr), Color::Black())));
        reveal(rb_recolor(RbTree::Node(right_node, grandparent, Color::Red, rl, rr),
            Color::Black));
        rewrite(rb_recolor(RbTree::Node(right_node, grandparent, Color::Red, rl, rr),
            Color::Black), RbTree::Node(right_node, grandparent, Color::Black(), rl, rr));
        reveal(rb_recolor_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Black, rl, rr)), Color::Black));
        rewrite(rb_recolor_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Black, rl, rr)), Color::Black), RbTree::Node(grandparent, above, Color::Black(), rb_recolor(RbTree::Node(left_node, grandparent, Color::Red(), ll, lr), Color::Black()), RbTree::Node(right_node, grandparent, Color::Black(), rl, rr)));
        reveal(rb_recolor(RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
            Color::Black));
        rewrite(rb_recolor(RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
            Color::Black), RbTree::Node(left_node, grandparent, Color::Black(), ll, lr));
        reveal(rb_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Black, rl, rr)), Color::Red));
        rewrite(rb_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Black, rl, rr)), Color::Red), RbTree::Node(grandparent, above, Color::Red(), RbTree::Node(left_node, grandparent, Color::Black(), ll, lr), RbTree::Node(right_node, grandparent, Color::Black(), rl, rr)));
        close();
    }
}

theorem rb_insert_fix_recolor_black_height(grandparent: struct rb_node*,
                                           above: struct rb_node*,
                                           left_node: struct rb_node*,
                                           right_node: struct rb_node*,
                                           ll: RbTree, lr: RbTree, rl: RbTree, rr: RbTree) {
    ensures black_height(rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Red, rl, rr))))
        == Nat::Succ(black_height(ll)) by {
        apply(rb_insert_fix_recolor_shape(grandparent, above, left_node, right_node,
            ll, lr, rl, rr));
        apply(black_height_red_node(grandparent, above,
            RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Black, rl, rr)));
        apply(black_height_black_node(left_node, grandparent, ll, lr));
        rewrite(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Red, rl, rr))), RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Black, rl, rr)));
        rewrite(black_height(RbTree::Node(grandparent, above, Color::Red,
            RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Black, rl, rr))), black_height(RbTree::Node(left_node, grandparent, Color::Black, ll, lr)));
        rewrite(black_height(RbTree::Node(left_node, grandparent, Color::Black, ll, lr)), Nat::Succ(black_height(ll)));
        close();
    }
}

theorem rb_insert_fix_recolor_root_is_red(grandparent: struct rb_node*,
                                          above: struct rb_node*,
                                          left_node: struct rb_node*,
                                          right_node: struct rb_node*,
                                          ll: RbTree, lr: RbTree, rl: RbTree, rr: RbTree) {
    ensures rb_color(rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Red, rl, rr)))) == Color::Red by {
        apply(rb_insert_fix_recolor_shape(grandparent, above, left_node, right_node,
            ll, lr, rl, rr));
        apply(rb_color_node(grandparent, above, Color::Red,
            RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Black, rl, rr)));
        rewrite(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(left_node, grandparent, Color::Red, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Red, rl, rr))), RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
                RbTree::Node(right_node, grandparent, Color::Black, rl, rr)));
        rewrite(rb_color(RbTree::Node(grandparent, above, Color::Red,
            RbTree::Node(left_node, grandparent, Color::Black, ll, lr),
            RbTree::Node(right_node, grandparent, Color::Black, rl, rr))), Color::Red);
        close();
    }
}

theorem ctx_insert_case1_left(above: struct rb_node*, grandparent: struct rb_node*,
                              parent: struct rb_node*, uncle: struct rb_node*,
                              a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires almost_rb_insert(RbTree::Node(parent, grandparent, Color::Red, a, b)) == 1;
    requires ctx_rb(Context::Left(grandparent, above, Color::Black,
        RbTree::Node(uncle, grandparent, Color::Red, c, d), up2),
        black_height(a), Color::Red) == 1;

    ensures is_rb(rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red, a, b),
            RbTree::Node(uncle, grandparent, Color::Red, c, d)))) == 1 by {
        apply(almost_rb_insert_node_left(parent, grandparent, Color::Red, a, b));
        apply(almost_rb_insert_node_right(parent, grandparent, Color::Red, a, b));
        apply(almost_rb_insert_node_black_heights(parent, grandparent, Color::Red, a, b));
        apply(ctx_rb_left_sibling(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, c, d), up2,
            black_height(a), Color::Red));
        apply(is_rb_node_left(uncle, grandparent, Color::Red, c, d));
        apply(is_rb_node_right(uncle, grandparent, Color::Red, c, d));
        apply(is_rb_node_black_heights(uncle, grandparent, Color::Red, c, d));
        apply(ctx_rb_left_height(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, c, d), up2,
            black_height(a), Color::Red));
        apply(black_height_red_node(uncle, grandparent, c, d));
        apply(is_rb_black_node(parent, grandparent, a, b));
        apply(is_rb_black_node(uncle, grandparent, c, d));
        apply(rb_root_black_black_node(parent, grandparent, a, b));
        apply(rb_root_black_black_node(uncle, grandparent, c, d));
        apply(black_height_black_node(parent, grandparent, a, b));
        apply(black_height_black_node(uncle, grandparent, c, d));
        have black_height(RbTree::Node(parent, grandparent, Color::Black, a, b))
            == black_height(RbTree::Node(uncle, grandparent, Color::Black, c, d)) by {
            rewrite(black_height(RbTree::Node(parent, grandparent, Color::Black, a, b)), Nat::Succ(black_height(a)));
            rewrite(black_height(RbTree::Node(uncle, grandparent, Color::Black, c, d)), Nat::Succ(black_height(c)));
            rewrite(black_height(a), black_height(c));
            close();
        }
        apply(is_rb_red_node(grandparent, above,
            RbTree::Node(parent, grandparent, Color::Black, a, b),
            RbTree::Node(uncle, grandparent, Color::Black, c, d)));
        apply(rb_insert_fix_recolor_shape(grandparent, above, parent, uncle, a, b, c, d));
        rewrite(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)));
        close();
    }

    ensures black_height(rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red, a, b),
            RbTree::Node(uncle, grandparent, Color::Red, c, d))))
        == Nat::Succ(black_height(a)) by {
        apply(rb_insert_fix_recolor_black_height(grandparent, above, parent, uncle,
            a, b, c, d));
        close();
    }

    ensures ctx_almost_rb_insert(up2, Nat::Succ(black_height(a))) == 1 by {
        apply(ctx_rb_left_black_up(grandparent, above,
            RbTree::Node(uncle, grandparent, Color::Red, c, d), up2,
            black_height(a), Color::Red));
        apply(ctx_almost_rb_insert_holds(up2, Nat::Succ(black_height(a))));
        close();
    }
}

theorem ctx_insert_case1_right(above: struct rb_node*, grandparent: struct rb_node*,
                               parent: struct rb_node*, uncle: struct rb_node*,
                               a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires almost_rb_insert(RbTree::Node(parent, grandparent, Color::Red, c, d)) == 1;
    requires ctx_rb(Context::Right(grandparent, above, Color::Black,
        RbTree::Node(uncle, grandparent, Color::Red, a, b), up2),
        black_height(c), Color::Red) == 1;

    ensures is_rb(rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b),
            RbTree::Node(parent, grandparent, Color::Red, c, d)))) == 1 by {
        apply(almost_rb_insert_node_left(parent, grandparent, Color::Red, c, d));
        apply(almost_rb_insert_node_right(parent, grandparent, Color::Red, c, d));
        apply(almost_rb_insert_node_black_heights(parent, grandparent, Color::Red, c, d));
        apply(ctx_rb_right_sibling(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b), up2,
            black_height(c), Color::Red));
        apply(is_rb_node_left(uncle, grandparent, Color::Red, a, b));
        apply(is_rb_node_right(uncle, grandparent, Color::Red, a, b));
        apply(is_rb_node_black_heights(uncle, grandparent, Color::Red, a, b));
        apply(ctx_rb_right_height(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b), up2,
            black_height(c), Color::Red));
        apply(black_height_red_node(uncle, grandparent, a, b));
        apply(is_rb_black_node(uncle, grandparent, a, b));
        apply(is_rb_black_node(parent, grandparent, c, d));
        apply(rb_root_black_black_node(uncle, grandparent, a, b));
        apply(rb_root_black_black_node(parent, grandparent, c, d));
        apply(black_height_black_node(uncle, grandparent, a, b));
        apply(black_height_black_node(parent, grandparent, c, d));
        have black_height(RbTree::Node(uncle, grandparent, Color::Black, a, b))
            == black_height(RbTree::Node(parent, grandparent, Color::Black, c, d)) by {
            rewrite(black_height(RbTree::Node(uncle, grandparent, Color::Black, a, b)), Nat::Succ(black_height(a)));
            rewrite(black_height(RbTree::Node(parent, grandparent, Color::Black, c, d)), Nat::Succ(black_height(c)));
            rewrite(black_height(a), black_height(c));
            close();
        }
        apply(is_rb_red_node(grandparent, above,
            RbTree::Node(uncle, grandparent, Color::Black, a, b),
            RbTree::Node(parent, grandparent, Color::Black, c, d)));
        apply(rb_insert_fix_recolor_shape(grandparent, above, uncle, parent, a, b, c, d));
        rewrite(rb_insert_fix_recolor(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d)));
        close();
    }

    ensures black_height(rb_insert_fix_recolor(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b),
            RbTree::Node(parent, grandparent, Color::Red, c, d))))
        == Nat::Succ(black_height(a)) by {
        apply(rb_insert_fix_recolor_black_height(grandparent, above, uncle, parent,
            a, b, c, d));
        close();
    }

    ensures ctx_almost_rb_insert(up2, Nat::Succ(black_height(c))) == 1 by {
        apply(ctx_rb_right_black_up(grandparent, above,
            RbTree::Node(uncle, grandparent, Color::Red, a, b), up2,
            black_height(c), Color::Red));
        apply(ctx_almost_rb_insert_holds(up2, Nat::Succ(black_height(c))));
        close();
    }
}

theorem rb_insert_fix_outer_left_shape(grandparent: struct rb_node*, above: struct rb_node*,
                                       parent: struct rb_node*, cursor: struct rb_node*,
                                       a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    ensures rb_insert_fix_outer_left(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b), c),
            d))
        == RbTree::Node(parent, above, Color::Black,
            RbTree::Node(cursor, parent, Color::Red, a, b),
            RbTree::Node(grandparent, parent, Color::Red,
                rb_reparent(c, grandparent), d)) by {
        reveal(rb_insert_fix_outer_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)));
        rewrite(rb_insert_fix_outer_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)), rb_recolor(rb_recolor_right(rb_rotate_right(RbTree::Node(grandparent, above, Color::Black(), RbTree::Node(parent, grandparent, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), a, b), c), d)), Color::Red()), Color::Black()));
        reveal(rb_rotate_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)));
        rewrite(rb_rotate_right(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d)), RbTree::Node(parent, above, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), a, b), RbTree::Node(grandparent, parent, Color::Black(), rb_reparent(c, grandparent), d)));
        reveal(rb_recolor_right(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Black,
                    rb_reparent(c, grandparent), d)), Color::Red));
        rewrite(rb_recolor_right(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Black,
                    rb_reparent(c, grandparent), d)), Color::Red), RbTree::Node(parent, above, Color::Red(), RbTree::Node(cursor, parent, Color::Red(), a, b), rb_recolor(RbTree::Node(grandparent, parent, Color::Black(), rb_reparent(c, grandparent), d), Color::Red())));
        reveal(rb_recolor(RbTree::Node(grandparent, parent, Color::Black,
            rb_reparent(c, grandparent), d), Color::Red));
        rewrite(rb_recolor(RbTree::Node(grandparent, parent, Color::Black,
            rb_reparent(c, grandparent), d), Color::Red), RbTree::Node(grandparent, parent, Color::Red(), rb_reparent(c, grandparent), d));
        reveal(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Red,
                    rb_reparent(c, grandparent), d)), Color::Black));
        rewrite(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Red,
                    rb_reparent(c, grandparent), d)), Color::Black), RbTree::Node(parent, above, Color::Black(), RbTree::Node(cursor, parent, Color::Red(), a, b), RbTree::Node(grandparent, parent, Color::Red(), rb_reparent(c, grandparent), d)));
        close();
    }
}

theorem rb_insert_fix_outer_right_shape(grandparent: struct rb_node*, above: struct rb_node*,
                                        parent: struct rb_node*, cursor: struct rb_node*,
                                        a: RbTree, b: RbTree, c: RbTree, d: RbTree) {
    ensures rb_insert_fix_outer_right(
        RbTree::Node(grandparent, above, Color::Black, a,
            RbTree::Node(parent, grandparent, Color::Red, b,
                RbTree::Node(cursor, parent, Color::Red, c, d))))
        == RbTree::Node(parent, above, Color::Black,
            RbTree::Node(grandparent, parent, Color::Red, a,
                rb_reparent(b, grandparent)),
            RbTree::Node(cursor, parent, Color::Red, c, d)) by {
        reveal(rb_insert_fix_outer_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))));
        rewrite(rb_insert_fix_outer_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))), rb_recolor(rb_recolor_left(rb_rotate_left(RbTree::Node(grandparent, above, Color::Black(), a, RbTree::Node(parent, grandparent, Color::Red(), b, RbTree::Node(cursor, parent, Color::Red(), c, d)))), Color::Red()), Color::Black()));
        reveal(rb_rotate_left(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))));
        rewrite(rb_rotate_left(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d)))), RbTree::Node(parent, above, Color::Red(), RbTree::Node(grandparent, parent, Color::Black(), a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red(), c, d)));
        reveal(rb_recolor_left(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Black, a,
                    rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Red));
        rewrite(rb_recolor_left(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Black, a,
                    rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Red), RbTree::Node(parent, above, Color::Red(), rb_recolor(RbTree::Node(grandparent, parent, Color::Black(), a, rb_reparent(b, grandparent)), Color::Red()), RbTree::Node(cursor, parent, Color::Red(), c, d)));
        reveal(rb_recolor(RbTree::Node(grandparent, parent, Color::Black, a,
            rb_reparent(b, grandparent)), Color::Red));
        rewrite(rb_recolor(RbTree::Node(grandparent, parent, Color::Black, a,
            rb_reparent(b, grandparent)), Color::Red), RbTree::Node(grandparent, parent, Color::Red(), a, rb_reparent(b, grandparent)));
        reveal(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Red, a,
                    rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Black));
        rewrite(rb_recolor(
            RbTree::Node(parent, above, Color::Red,
                RbTree::Node(grandparent, parent, Color::Red, a,
                    rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Black), RbTree::Node(parent, above, Color::Black(), RbTree::Node(grandparent, parent, Color::Red(), a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red(), c, d)));
        close();
    }
}

theorem ctx_insert_case3_left(above: struct rb_node*, grandparent: struct rb_node*,
                              parent: struct rb_node*, cursor: struct rb_node*,
                              a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, a, b)) == 1;
    requires rb_root_black(d) == 1;
    requires ctx_rb(
        Context::Left(parent, grandparent, Color::Red, c,
            Context::Left(grandparent, above, Color::Black, d, up2)),
        black_height(a), Color::Black) == 1;

    ensures is_rb_root(plug(up2, rb_insert_fix_outer_left(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, a, b), c),
            d)))) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, a, b));
        apply(is_rb_node_right(cursor, parent, Color::Red, a, b));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, a, b));
        apply(is_rb_red_node_children_are_black(cursor, parent, a, b));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, a, b));
        apply(ctx_rb_left_sibling(parent, grandparent, Color::Red, c,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(a), Color::Black));
        apply(ctx_rb_left_height(parent, grandparent, Color::Red, c,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(a), Color::Black));
        apply(ctx_rb_left_colors(parent, grandparent, Color::Red, c,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(a), Color::Black));
        apply(node_color_ok_red_right(Color::Black, rb_color(c)));
        apply(rb_root_black_is_color_black(c));
        apply(ctx_rb_left_red_up(parent, grandparent, c,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(a), Color::Black));
        apply(ctx_rb_left_sibling(grandparent, above, Color::Black, d, up2,
            black_height(a), Color::Red));
        apply(ctx_rb_left_height(grandparent, above, Color::Black, d, up2,
            black_height(a), Color::Red));
        apply(ctx_rb_left_black_up(grandparent, above, d, up2,
            black_height(a), Color::Red));
        apply(nat_eq_symmetric(black_height(a), black_height(b)));
        apply(nat_eq_transitive(black_height(b), black_height(a), black_height(c)));
        apply(nat_eq_symmetric(black_height(a), black_height(c)));
        apply(nat_eq_transitive(black_height(c), black_height(a), black_height(d)));
        have rb_root_black(c) == 1;
        apply(rb_insert_fix_outer_left_restores(grandparent, above, parent, cursor,
            a, b, c, d));
        apply(rb_insert_fix_outer_left_shape(grandparent, above, parent, cursor, a, b, c, d));
        apply(black_height_black_node(parent, above,
            RbTree::Node(cursor, parent, Color::Red, a, b),
            RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d)));
        apply(black_height_red_node(cursor, parent, a, b));
        apply(rb_color_node(parent, above, Color::Black,
            RbTree::Node(cursor, parent, Color::Red, a, b),
            RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d)));
        have black_height(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, a, b), c),
                    d))) == Nat::Succ(black_height(a)) by {
            rewrite(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, a, b), c),
                    d)), RbTree::Node(parent, above, Color::Black,
                    RbTree::Node(cursor, parent, Color::Red, a, b),
                    RbTree::Node(grandparent, parent, Color::Red,
                        rb_reparent(c, grandparent), d)));
            rewrite(black_height(RbTree::Node(parent, above, Color::Black,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Red,
                    rb_reparent(c, grandparent), d))), Nat::Succ(black_height(RbTree::Node(cursor, parent, Color::Red, a, b))));
            rewrite(black_height(RbTree::Node(cursor, parent, Color::Red, a, b)), black_height(a));
            close();
        }
        have rb_color(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, a, b), c),
                    d))) == Color::Black by {
            rewrite(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, a, b), c),
                    d)), RbTree::Node(parent, above, Color::Black,
                    RbTree::Node(cursor, parent, Color::Red, a, b),
                    RbTree::Node(grandparent, parent, Color::Red,
                        rb_reparent(c, grandparent), d)));
            rewrite(rb_color(RbTree::Node(parent, above, Color::Black,
                RbTree::Node(cursor, parent, Color::Red, a, b),
                RbTree::Node(grandparent, parent, Color::Red,
                    rb_reparent(c, grandparent), d))), Color::Black);
            close();
        }
        have ctx_rb(up2,
                black_height(rb_insert_fix_outer_left(
                    RbTree::Node(grandparent, above, Color::Black,
                        RbTree::Node(parent, grandparent, Color::Red,
                            RbTree::Node(cursor, parent, Color::Red, a, b), c),
                        d))),
                rb_color(rb_insert_fix_outer_left(
                    RbTree::Node(grandparent, above, Color::Black,
                        RbTree::Node(parent, grandparent, Color::Red,
                            RbTree::Node(cursor, parent, Color::Red, a, b), c),
                        d)))) == 1 by {
            rewrite(black_height(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, a, b), c),
                    d))), Nat::Succ(black_height(a)));
            rewrite(rb_color(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, a, b), c),
                    d))), Color::Black);
            close();
        }
        apply(plug_rb_from_ctx_rb(up2, rb_insert_fix_outer_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, a, b), c),
                d))));
        close();
    }
}

theorem ctx_insert_case3_right(above: struct rb_node*, grandparent: struct rb_node*,
                               parent: struct rb_node*, cursor: struct rb_node*,
                               a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, c, d)) == 1;
    requires rb_root_black(a) == 1;
    requires ctx_rb(
        Context::Right(parent, grandparent, Color::Red, b,
            Context::Right(grandparent, above, Color::Black, a, up2)),
        black_height(c), Color::Black) == 1;

    ensures is_rb_root(plug(up2, rb_insert_fix_outer_right(
        RbTree::Node(grandparent, above, Color::Black, a,
            RbTree::Node(parent, grandparent, Color::Red, b,
                RbTree::Node(cursor, parent, Color::Red, c, d)))))) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, c, d));
        apply(is_rb_node_right(cursor, parent, Color::Red, c, d));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, c, d));
        apply(is_rb_red_node_children_are_black(cursor, parent, c, d));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, c, d));
        apply(ctx_rb_right_sibling(parent, grandparent, Color::Red, b,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(c), Color::Black));
        apply(ctx_rb_right_height(parent, grandparent, Color::Red, b,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(c), Color::Black));
        apply(ctx_rb_right_colors(parent, grandparent, Color::Red, b,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(c), Color::Black));
        apply(node_color_ok_red_left(rb_color(b), Color::Black));
        apply(rb_root_black_is_color_black(b));
        apply(ctx_rb_right_red_up(parent, grandparent, b,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(c), Color::Black));
        apply(ctx_rb_right_sibling(grandparent, above, Color::Black, a, up2,
            black_height(c), Color::Red));
        apply(ctx_rb_right_height(grandparent, above, Color::Black, a, up2,
            black_height(c), Color::Red));
        apply(ctx_rb_right_black_up(grandparent, above, a, up2,
            black_height(c), Color::Red));
        apply(nat_eq_symmetric(black_height(b), black_height(c)));
        apply(nat_eq_transitive(black_height(a), black_height(c), black_height(b)));
        have rb_root_black(b) == 1;
        apply(rb_insert_fix_outer_right_restores(grandparent, above, parent, cursor,
            a, b, c, d));
        apply(rb_insert_fix_outer_right_shape(grandparent, above, parent, cursor, a, b, c, d));
        apply(black_height_black_node(parent, above,
            RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)),
            RbTree::Node(cursor, parent, Color::Red, c, d)));
        apply(black_height_red_node(grandparent, parent, a, rb_reparent(b, grandparent)));
        apply(rb_color_node(parent, above, Color::Black,
            RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)),
            RbTree::Node(cursor, parent, Color::Red, c, d)));
        have black_height(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red, b,
                        RbTree::Node(cursor, parent, Color::Red, c, d)))))
            == Nat::Succ(black_height(c)) by {
            rewrite(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red, b,
                        RbTree::Node(cursor, parent, Color::Red, c, d)))), RbTree::Node(parent, above, Color::Black,
                    RbTree::Node(grandparent, parent, Color::Red, a,
                        rb_reparent(b, grandparent)),
                    RbTree::Node(cursor, parent, Color::Red, c, d)));
            rewrite(black_height(RbTree::Node(parent, above, Color::Black,
                RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d))), Nat::Succ(black_height(RbTree::Node(grandparent, parent, Color::Red, a,
                    rb_reparent(b, grandparent)))));
            rewrite(black_height(RbTree::Node(grandparent, parent, Color::Red, a,
                rb_reparent(b, grandparent))), black_height(a));
            rewrite(black_height(a), black_height(c));
            close();
        }
        have rb_color(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red, b,
                        RbTree::Node(cursor, parent, Color::Red, c, d)))))
            == Color::Black by {
            rewrite(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red, b,
                        RbTree::Node(cursor, parent, Color::Red, c, d)))), RbTree::Node(parent, above, Color::Black,
                    RbTree::Node(grandparent, parent, Color::Red, a,
                        rb_reparent(b, grandparent)),
                    RbTree::Node(cursor, parent, Color::Red, c, d)));
            rewrite(rb_color(RbTree::Node(parent, above, Color::Black,
                RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)),
                RbTree::Node(cursor, parent, Color::Red, c, d))), Color::Black);
            close();
        }
        have ctx_rb(up2,
                black_height(rb_insert_fix_outer_right(
                    RbTree::Node(grandparent, above, Color::Black, a,
                        RbTree::Node(parent, grandparent, Color::Red, b,
                            RbTree::Node(cursor, parent, Color::Red, c, d))))),
                rb_color(rb_insert_fix_outer_right(
                    RbTree::Node(grandparent, above, Color::Black, a,
                        RbTree::Node(parent, grandparent, Color::Red, b,
                            RbTree::Node(cursor, parent, Color::Red, c, d)))))) == 1 by {
            rewrite(black_height(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red, b,
                        RbTree::Node(cursor, parent, Color::Red, c, d))))), Nat::Succ(black_height(c)));
            rewrite(rb_color(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red, b,
                        RbTree::Node(cursor, parent, Color::Red, c, d))))), Color::Black);
            close();
        }
        apply(plug_rb_from_ctx_rb(up2, rb_insert_fix_outer_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red, b,
                    RbTree::Node(cursor, parent, Color::Red, c, d))))));
        close();
    }
}

theorem ctx_insert_case2_left(above: struct rb_node*, grandparent: struct rb_node*,
                              parent: struct rb_node*, cursor: struct rb_node*,
                              a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, b, c)) == 1;
    requires rb_root_black(d) == 1;
    requires ctx_rb(
        Context::Right(parent, grandparent, Color::Red, a,
            Context::Left(grandparent, above, Color::Black, d, up2)),
        black_height(b), Color::Black) == 1;

    ensures is_rb_root(plug(up2, rb_insert_fix_outer_left(rb_insert_fix_inner_left(
        RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red, a,
                RbTree::Node(cursor, parent, Color::Red, b, c)),
            d))))) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_right(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, b, c));
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        apply(ctx_rb_right_sibling(parent, grandparent, Color::Red, a,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(b), Color::Black));
        apply(ctx_rb_right_height(parent, grandparent, Color::Red, a,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(b), Color::Black));
        apply(ctx_rb_right_colors(parent, grandparent, Color::Red, a,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(b), Color::Black));
        apply(node_color_ok_red_left(rb_color(a), Color::Black));
        apply(rb_root_black_is_color_black(a));
        apply(ctx_rb_right_red_up(parent, grandparent, a,
            Context::Left(grandparent, above, Color::Black, d, up2),
            black_height(b), Color::Black));
        apply(ctx_rb_left_sibling(grandparent, above, Color::Black, d, up2,
            black_height(b), Color::Red));
        apply(ctx_rb_left_height(grandparent, above, Color::Black, d, up2,
            black_height(b), Color::Red));
        apply(ctx_rb_left_black_up(grandparent, above, d, up2,
            black_height(b), Color::Red));
        apply(nat_eq_symmetric(black_height(b), black_height(c)));
        apply(nat_eq_transitive(black_height(c), black_height(b), black_height(d)));
        have rb_root_black(a) == 1;
        apply(rb_insert_fix_inner_left_restores(grandparent, above, parent, cursor,
            a, b, c, d));
        apply(rb_insert_fix_inner_left_becomes_outer(grandparent, above, parent, cursor,
            a, b, c, d));
        apply(rb_insert_fix_outer_left_shape(grandparent, above, cursor, parent,
            a, rb_reparent(b, parent), c, d));
        apply(black_height_black_node(cursor, above,
            RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)),
            RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d)));
        apply(black_height_red_node(parent, cursor, a, rb_reparent(b, parent)));
        apply(rb_color_node(cursor, above, Color::Black,
            RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)),
            RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d)));
        have black_height(rb_insert_fix_outer_left(rb_insert_fix_inner_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a,
                        RbTree::Node(cursor, parent, Color::Red, b, c)),
                    d)))) == Nat::Succ(black_height(b)) by {
            rewrite(rb_insert_fix_inner_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a,
                        RbTree::Node(cursor, parent, Color::Red, b, c)),
                    d)), RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(cursor, grandparent, Color::Red,
                        RbTree::Node(parent, cursor, Color::Red, a,
                            rb_reparent(b, parent)), c),
                    d));
            rewrite(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(cursor, grandparent, Color::Red,
                        RbTree::Node(parent, cursor, Color::Red, a,
                            rb_reparent(b, parent)), c),
                    d)), RbTree::Node(cursor, above, Color::Black,
                    RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)),
                    RbTree::Node(grandparent, cursor, Color::Red,
                        rb_reparent(c, grandparent), d)));
            rewrite(black_height(RbTree::Node(cursor, above, Color::Black,
                RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)),
                RbTree::Node(grandparent, cursor, Color::Red,
                    rb_reparent(c, grandparent), d))), Nat::Succ(black_height(RbTree::Node(parent, cursor, Color::Red, a,
                    rb_reparent(b, parent)))));
            rewrite(black_height(RbTree::Node(parent, cursor, Color::Red, a,
                rb_reparent(b, parent))), black_height(a));
            rewrite(black_height(a), black_height(b));
            close();
        }
        have rb_color(rb_insert_fix_outer_left(rb_insert_fix_inner_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a,
                        RbTree::Node(cursor, parent, Color::Red, b, c)),
                    d)))) == Color::Black by {
            rewrite(rb_insert_fix_inner_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a,
                        RbTree::Node(cursor, parent, Color::Red, b, c)),
                    d)), RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(cursor, grandparent, Color::Red,
                        RbTree::Node(parent, cursor, Color::Red, a,
                            rb_reparent(b, parent)), c),
                    d));
            rewrite(rb_insert_fix_outer_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(cursor, grandparent, Color::Red,
                        RbTree::Node(parent, cursor, Color::Red, a,
                            rb_reparent(b, parent)), c),
                    d)), RbTree::Node(cursor, above, Color::Black,
                    RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)),
                    RbTree::Node(grandparent, cursor, Color::Red,
                        rb_reparent(c, grandparent), d)));
            rewrite(rb_color(RbTree::Node(cursor, above, Color::Black,
                RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)),
                RbTree::Node(grandparent, cursor, Color::Red,
                    rb_reparent(c, grandparent), d))), Color::Black);
            close();
        }
        have ctx_rb(up2,
                black_height(rb_insert_fix_outer_left(rb_insert_fix_inner_left(
                    RbTree::Node(grandparent, above, Color::Black,
                        RbTree::Node(parent, grandparent, Color::Red, a,
                            RbTree::Node(cursor, parent, Color::Red, b, c)),
                        d)))),
                rb_color(rb_insert_fix_outer_left(rb_insert_fix_inner_left(
                    RbTree::Node(grandparent, above, Color::Black,
                        RbTree::Node(parent, grandparent, Color::Red, a,
                            RbTree::Node(cursor, parent, Color::Red, b, c)),
                        d))))) == 1 by {
            rewrite(black_height(rb_insert_fix_outer_left(rb_insert_fix_inner_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a,
                        RbTree::Node(cursor, parent, Color::Red, b, c)),
                    d)))), Nat::Succ(black_height(b)));
            rewrite(rb_color(rb_insert_fix_outer_left(rb_insert_fix_inner_left(
                RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a,
                        RbTree::Node(cursor, parent, Color::Red, b, c)),
                    d)))), Color::Black);
            close();
        }
        apply(plug_rb_from_ctx_rb(up2, rb_insert_fix_outer_left(rb_insert_fix_inner_left(
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a,
                    RbTree::Node(cursor, parent, Color::Red, b, c)),
                d)))));
        close();
    }
}

theorem ctx_insert_case2_right(above: struct rb_node*, grandparent: struct rb_node*,
                               parent: struct rb_node*, cursor: struct rb_node*,
                               a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, b, c)) == 1;
    requires rb_root_black(a) == 1;
    requires ctx_rb(
        Context::Left(parent, grandparent, Color::Red, d,
            Context::Right(grandparent, above, Color::Black, a, up2)),
        black_height(b), Color::Black) == 1;

    ensures is_rb_root(plug(up2, rb_insert_fix_outer_right(rb_insert_fix_inner_right(
        RbTree::Node(grandparent, above, Color::Black, a,
            RbTree::Node(parent, grandparent, Color::Red,
                RbTree::Node(cursor, parent, Color::Red, b, c), d)))))) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_right(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, b, c));
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        apply(ctx_rb_left_sibling(parent, grandparent, Color::Red, d,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(b), Color::Black));
        apply(ctx_rb_left_height(parent, grandparent, Color::Red, d,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(b), Color::Black));
        apply(ctx_rb_left_colors(parent, grandparent, Color::Red, d,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(b), Color::Black));
        apply(node_color_ok_red_right(Color::Black, rb_color(d)));
        apply(rb_root_black_is_color_black(d));
        apply(ctx_rb_left_red_up(parent, grandparent, d,
            Context::Right(grandparent, above, Color::Black, a, up2),
            black_height(b), Color::Black));
        apply(ctx_rb_right_sibling(grandparent, above, Color::Black, a, up2,
            black_height(b), Color::Red));
        apply(ctx_rb_right_height(grandparent, above, Color::Black, a, up2,
            black_height(b), Color::Red));
        apply(ctx_rb_right_black_up(grandparent, above, a, up2,
            black_height(b), Color::Red));
        apply(nat_eq_symmetric(black_height(b), black_height(c)));
        apply(nat_eq_transitive(black_height(c), black_height(b), black_height(d)));
        have rb_root_black(d) == 1;
        apply(rb_insert_fix_inner_right_restores(grandparent, above, parent, cursor,
            a, b, c, d));
        apply(rb_insert_fix_inner_right_becomes_outer(grandparent, above, parent, cursor,
            a, b, c, d));
        apply(rb_insert_fix_outer_right_shape(grandparent, above, cursor, parent,
            a, b, rb_reparent(c, parent), d));
        apply(black_height_black_node(cursor, above,
            RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)),
            RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        apply(black_height_red_node(grandparent, cursor, a, rb_reparent(b, grandparent)));
        apply(rb_color_node(cursor, above, Color::Black,
            RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)),
            RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        have black_height(rb_insert_fix_outer_right(rb_insert_fix_inner_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, b, c), d)))))
            == Nat::Succ(black_height(b)) by {
            rewrite(rb_insert_fix_inner_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, b, c), d))), RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(cursor, grandparent, Color::Red, b,
                        RbTree::Node(parent, cursor, Color::Red,
                            rb_reparent(c, parent), d))));
            rewrite(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(cursor, grandparent, Color::Red, b,
                        RbTree::Node(parent, cursor, Color::Red,
                            rb_reparent(c, parent), d)))), RbTree::Node(cursor, above, Color::Black,
                    RbTree::Node(grandparent, cursor, Color::Red, a,
                        rb_reparent(b, grandparent)),
                    RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
            rewrite(black_height(RbTree::Node(cursor, above, Color::Black,
                RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)),
                RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), Nat::Succ(black_height(RbTree::Node(grandparent, cursor, Color::Red, a,
                    rb_reparent(b, grandparent)))));
            rewrite(black_height(RbTree::Node(grandparent, cursor, Color::Red, a,
                rb_reparent(b, grandparent))), black_height(a));
            rewrite(black_height(a), black_height(b));
            close();
        }
        have rb_color(rb_insert_fix_outer_right(rb_insert_fix_inner_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, b, c), d)))))
            == Color::Black by {
            rewrite(rb_insert_fix_inner_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, b, c), d))), RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(cursor, grandparent, Color::Red, b,
                        RbTree::Node(parent, cursor, Color::Red,
                            rb_reparent(c, parent), d))));
            rewrite(rb_insert_fix_outer_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(cursor, grandparent, Color::Red, b,
                        RbTree::Node(parent, cursor, Color::Red,
                            rb_reparent(c, parent), d)))), RbTree::Node(cursor, above, Color::Black,
                    RbTree::Node(grandparent, cursor, Color::Red, a,
                        rb_reparent(b, grandparent)),
                    RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
            rewrite(rb_color(RbTree::Node(cursor, above, Color::Black,
                RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)),
                RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), Color::Black);
            close();
        }
        have ctx_rb(up2,
                black_height(rb_insert_fix_outer_right(rb_insert_fix_inner_right(
                    RbTree::Node(grandparent, above, Color::Black, a,
                        RbTree::Node(parent, grandparent, Color::Red,
                            RbTree::Node(cursor, parent, Color::Red, b, c), d))))),
                rb_color(rb_insert_fix_outer_right(rb_insert_fix_inner_right(
                    RbTree::Node(grandparent, above, Color::Black, a,
                        RbTree::Node(parent, grandparent, Color::Red,
                            RbTree::Node(cursor, parent, Color::Red, b, c), d)))))) == 1 by {
            rewrite(black_height(rb_insert_fix_outer_right(rb_insert_fix_inner_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, b, c), d))))), Nat::Succ(black_height(b)));
            rewrite(rb_color(rb_insert_fix_outer_right(rb_insert_fix_inner_right(
                RbTree::Node(grandparent, above, Color::Black, a,
                    RbTree::Node(parent, grandparent, Color::Red,
                        RbTree::Node(cursor, parent, Color::Red, b, c), d))))), Color::Black);
            close();
        }
        apply(plug_rb_from_ctx_rb(up2, rb_insert_fix_outer_right(rb_insert_fix_inner_right(
            RbTree::Node(grandparent, above, Color::Black, a,
                RbTree::Node(parent, grandparent, Color::Red,
                    RbTree::Node(cursor, parent, Color::Red, b, c), d))))));
        close();
    }
}

theorem plug_left_frame(identity: struct rb_node*, grandparent: struct rb_node*, color: Color,
                        sibling_model: RbTree, up_model: Context, sub: RbTree) {
    ensures plug(Context::Left(identity, grandparent, color, sibling_model, up_model), sub)
        == plug(up_model, RbTree::Node(identity, grandparent, color, sub, sibling_model)) by {
        reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model), sub));
        rewrite(plug(Context::Left(identity, grandparent, color, sibling_model, up_model), sub), plug(up_model, RbTree::Node(identity, grandparent, color, sub, sibling_model)));
        close();
    }
}

theorem plug_right_frame(identity: struct rb_node*, grandparent: struct rb_node*, color: Color,
                         sibling_model: RbTree, up_model: Context, sub: RbTree) {
    ensures plug(Context::Right(identity, grandparent, color, sibling_model, up_model), sub)
        == plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, sub)) by {
        reveal(plug(Context::Right(identity, grandparent, color, sibling_model, up_model), sub));
        rewrite(plug(Context::Right(identity, grandparent, color, sibling_model, up_model), sub), plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, sub)));
        close();
    }
}

theorem plug_left_in_left(above: struct rb_node*, grandparent: struct rb_node*,
                          parent: struct rb_node*, gcolor: Color, pcolor: Color,
                          sibling_model: RbTree, uncle: RbTree, up2: Context, sub: RbTree) {
    ensures plug(Context::Left(parent, grandparent, pcolor, sibling_model,
            Context::Left(grandparent, above, gcolor, uncle, up2)), sub)
        == plug(up2, RbTree::Node(grandparent, above, gcolor,
            RbTree::Node(parent, grandparent, pcolor, sub, sibling_model), uncle)) by {
        apply(plug_left_frame(parent, grandparent, pcolor, sibling_model,
            Context::Left(grandparent, above, gcolor, uncle, up2), sub));
        apply(plug_left_frame(grandparent, above, gcolor, uncle, up2,
            RbTree::Node(parent, grandparent, pcolor, sub, sibling_model)));
        rewrite(plug(Context::Left(parent, grandparent, pcolor, sibling_model,
                Context::Left(grandparent, above, gcolor, uncle, up2)), sub), plug(Context::Left(grandparent, above, gcolor, uncle, up2),
                RbTree::Node(parent, grandparent, pcolor, sub, sibling_model)));
        close();
    }
}

theorem plug_right_in_left(above: struct rb_node*, grandparent: struct rb_node*,
                           parent: struct rb_node*, gcolor: Color, pcolor: Color,
                           sibling_model: RbTree, uncle: RbTree, up2: Context, sub: RbTree) {
    ensures plug(Context::Right(parent, grandparent, pcolor, sibling_model,
            Context::Left(grandparent, above, gcolor, uncle, up2)), sub)
        == plug(up2, RbTree::Node(grandparent, above, gcolor,
            RbTree::Node(parent, grandparent, pcolor, sibling_model, sub), uncle)) by {
        apply(plug_right_frame(parent, grandparent, pcolor, sibling_model,
            Context::Left(grandparent, above, gcolor, uncle, up2), sub));
        apply(plug_left_frame(grandparent, above, gcolor, uncle, up2,
            RbTree::Node(parent, grandparent, pcolor, sibling_model, sub)));
        rewrite(plug(Context::Right(parent, grandparent, pcolor, sibling_model,
                Context::Left(grandparent, above, gcolor, uncle, up2)), sub), plug(Context::Left(grandparent, above, gcolor, uncle, up2),
                RbTree::Node(parent, grandparent, pcolor, sibling_model, sub)));
        close();
    }
}

theorem plug_left_in_right(above: struct rb_node*, grandparent: struct rb_node*,
                           parent: struct rb_node*, gcolor: Color, pcolor: Color,
                           sibling_model: RbTree, uncle: RbTree, up2: Context, sub: RbTree) {
    ensures plug(Context::Left(parent, grandparent, pcolor, sibling_model,
            Context::Right(grandparent, above, gcolor, uncle, up2)), sub)
        == plug(up2, RbTree::Node(grandparent, above, gcolor, uncle,
            RbTree::Node(parent, grandparent, pcolor, sub, sibling_model))) by {
        apply(plug_left_frame(parent, grandparent, pcolor, sibling_model,
            Context::Right(grandparent, above, gcolor, uncle, up2), sub));
        apply(plug_right_frame(grandparent, above, gcolor, uncle, up2,
            RbTree::Node(parent, grandparent, pcolor, sub, sibling_model)));
        rewrite(plug(Context::Left(parent, grandparent, pcolor, sibling_model,
                Context::Right(grandparent, above, gcolor, uncle, up2)), sub), plug(Context::Right(grandparent, above, gcolor, uncle, up2),
                RbTree::Node(parent, grandparent, pcolor, sub, sibling_model)));
        close();
    }
}

theorem plug_right_in_right(above: struct rb_node*, grandparent: struct rb_node*,
                            parent: struct rb_node*, gcolor: Color, pcolor: Color,
                            sibling_model: RbTree, uncle: RbTree, up2: Context, sub: RbTree) {
    ensures plug(Context::Right(parent, grandparent, pcolor, sibling_model,
            Context::Right(grandparent, above, gcolor, uncle, up2)), sub)
        == plug(up2, RbTree::Node(grandparent, above, gcolor, uncle,
            RbTree::Node(parent, grandparent, pcolor, sibling_model, sub))) by {
        apply(plug_right_frame(parent, grandparent, pcolor, sibling_model,
            Context::Right(grandparent, above, gcolor, uncle, up2), sub));
        apply(plug_right_frame(grandparent, above, gcolor, uncle, up2,
            RbTree::Node(parent, grandparent, pcolor, sibling_model, sub)));
        rewrite(plug(Context::Right(parent, grandparent, pcolor, sibling_model,
                Context::Right(grandparent, above, gcolor, uncle, up2)), sub), plug(Context::Right(grandparent, above, gcolor, uncle, up2),
                RbTree::Node(parent, grandparent, pcolor, sibling_model, sub)));
        close();
    }
}

theorem ctx_insert_case2_left_step(above: struct rb_node*, grandparent: struct rb_node*,
                                   parent: struct rb_node*, cursor: struct rb_node*,
                                   a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, b, c)) == 1;
    requires rb_root_black(d) == 1;
    requires ctx_rb(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, b, c)), 0) == 1;

    ensures rb_inorder(plug(Context::Left(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))))
        == rb_inorder(plug(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, b, c))) by {
        apply(plug_left_in_left(above, grandparent, cursor, Color::Black, Color::Red, c, d, up2, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))));
        apply(plug_right_in_left(above, grandparent, parent, Color::Black, Color::Red, a, d, up2, RbTree::Node(cursor, parent, Color::Red, b, c)));
        apply(rb_insert_fix_inner_left_becomes_outer(grandparent, above, parent, cursor, a, b, c, d));
        apply(rb_insert_fix_inner_left_preserves_inorder(RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, a, RbTree::Node(cursor, parent, Color::Red, b, c)), d)));
        apply(plug_inorder_transport(up2, rb_insert_fix_inner_left(RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, a, RbTree::Node(cursor, parent, Color::Red, b, c)), d)), RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, a, RbTree::Node(cursor, parent, Color::Red, b, c)), d)));
        rewrite(plug(Context::Left(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))), plug(up2, RbTree::Node(grandparent, above, Color::Black, RbTree::Node(cursor, grandparent, Color::Red, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), c), d)));
        rewrite(plug(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, b, c)), plug(up2, RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, a, RbTree::Node(cursor, parent, Color::Red, b, c)), d)));
        rewrite(RbTree::Node(grandparent, above, Color::Black, RbTree::Node(cursor, grandparent, Color::Red, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), c), d), rb_insert_fix_inner_left(RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, a, RbTree::Node(cursor, parent, Color::Red, b, c)), d)));
        close();
    }

    ensures is_rb(RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_right(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, b, c));
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        apply(black_height_red_node(cursor, parent, b, c));
        apply(ctx_rb_right_sibling(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(ctx_rb_right_height(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(ctx_rb_right_colors(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(node_color_ok_red_left(rb_color(a), Color::Black));
        apply(rb_root_black_is_color_black(a));
        apply(rb_reparent_preserves_is_rb(b, parent));
        apply(rb_reparent_preserves_black_height(b, parent));
        apply(rb_reparent_preserves_rb_root_black(b, parent));
        have is_rb(rb_reparent(b, parent)) == 1;
        have black_height(a) == black_height(rb_reparent(b, parent));
        have rb_root_black(a) == 1;
        have rb_root_black(rb_reparent(b, parent)) == 1;
        apply(is_rb_red_node(parent, cursor, a, rb_reparent(b, parent)));
        close();
    }

    ensures ctx_rb(Context::Left(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), black_height(RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))), Color::Black) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_right(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, b, c));
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        apply(black_height_red_node(cursor, parent, b, c));
        apply(black_height_red_node(parent, cursor, a, rb_reparent(b, parent)));
        apply(ctx_rb_right_height(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(rb_root_black_is_color_black(c));
        apply(color_black_black());
        have color_black(rb_color(c)) == 1;
        apply(node_color_ok_red(Color::Black, rb_color(c)));
        apply(ctx_rb_right_red_up(parent, grandparent, a, Context::Left(grandparent, above, Color::Black, d, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(frame_black_height_red(black_height(RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)))));
        have black_height(RbTree::Node(parent, cursor, Color::Red(), a, rb_reparent(b, parent))) == black_height(c);
        have ctx_rb(Context::Left(grandparent, above, Color::Black(), d, up2), frame_black_height(Color::Red(), black_height(RbTree::Node(parent, cursor, Color::Red(), a, rb_reparent(b, parent)))), Color::Red()) == 1;
        apply(ctx_rb_left_frame(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2), black_height(RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))), Color::Black));
        close();
    }

    ensures rb_parent_consistent(plug(Context::Left(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(ctx_consistent_right_focus(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(ctx_consistent_right_sibling(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(ctx_consistent_right_up(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(rb_parent_consistent_node_left(cursor, parent, Color::Red, b, c, parent));
        apply(rb_parent_consistent_node_right(cursor, parent, Color::Red, b, c, parent));
        apply(rb_reparent_parent_consistent(b, cursor, parent));
        apply(rb_node_is_reflexive(cursor));
        apply(rb_node_is_reflexive(grandparent));
        apply(rb_parent_consistent_node(parent, cursor, Color::Red, a, rb_reparent(b, parent), cursor));
        apply(rb_parent_consistent_node(cursor, grandparent, Color::Red, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), c, grandparent));
        apply(ctx_consistent_swap(Context::Left(grandparent, above, Color::Black, d, up2), parent, grandparent, Color::Red, a, RbTree::Node(cursor, parent, Color::Red, b, c), RbTree::Node(cursor, grandparent, Color::Red, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), c), 0));
        apply(ctx_consistent_left_frame(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), 0));
        apply(plug_parent_consistent_transport(Context::Left(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), 0));
        close();
    }

    ensures rb_root_black(b) == 1 by {
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        close();
    }
}

theorem ctx_insert_case2_right_step(above: struct rb_node*, grandparent: struct rb_node*,
                                    parent: struct rb_node*, cursor: struct rb_node*,
                                    a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, b, c)) == 1;
    requires rb_root_black(a) == 1;
    requires ctx_rb(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, b, c)), 0) == 1;

    ensures rb_inorder(plug(Context::Right(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)))
        == rb_inorder(plug(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, b, c))) by {
        apply(plug_right_in_right(above, grandparent, cursor, Color::Black, Color::Red, b, a, up2, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        apply(plug_left_in_right(above, grandparent, parent, Color::Black, Color::Red, d, a, up2, RbTree::Node(cursor, parent, Color::Red, b, c)));
        apply(rb_insert_fix_inner_right_becomes_outer(grandparent, above, parent, cursor, a, b, c, d));
        apply(rb_insert_fix_inner_right_preserves_inorder(RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, b, c), d))));
        apply(plug_inorder_transport(up2, rb_insert_fix_inner_right(RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, b, c), d))), RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, b, c), d))));
        rewrite(plug(Context::Right(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)), plug(up2, RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(cursor, grandparent, Color::Red, b, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)))));
        rewrite(plug(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, b, c)), plug(up2, RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, b, c), d))));
        rewrite(RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(cursor, grandparent, Color::Red, b, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), rb_insert_fix_inner_right(RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, b, c), d))));
        close();
    }

    ensures is_rb(RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_right(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, b, c));
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        apply(black_height_red_node(cursor, parent, b, c));
        apply(ctx_rb_left_sibling(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(ctx_rb_left_height(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(ctx_rb_left_colors(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(node_color_ok_red_right(Color::Black, rb_color(d)));
        apply(rb_root_black_is_color_black(d));
        apply(rb_reparent_preserves_is_rb(c, parent));
        apply(rb_reparent_preserves_black_height(c, parent));
        apply(rb_reparent_preserves_rb_root_black(c, parent));
        have is_rb(rb_reparent(c, parent)) == 1;
        have rb_root_black(rb_reparent(c, parent)) == 1;
        have black_height(rb_reparent(c, parent)) == black_height(d);
        have rb_root_black(d) == 1;
        apply(is_rb_red_node(parent, cursor, rb_reparent(c, parent), d));
        close();
    }

    ensures ctx_rb(Context::Right(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), black_height(RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)), Color::Black) == 1 by {
        apply(is_rb_node_left(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_right(cursor, parent, Color::Red, b, c));
        apply(is_rb_node_black_heights(cursor, parent, Color::Red, b, c));
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        apply(black_height_red_node(cursor, parent, b, c));
        apply(black_height_red_node(parent, cursor, rb_reparent(c, parent), d));
        apply(ctx_rb_left_height(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(rb_root_black_is_color_black(b));
        apply(color_black_black());
        have color_black(rb_color(b)) == 1;
        apply(node_color_ok_red(rb_color(b), Color::Black));
        apply(rb_reparent_preserves_black_height(c, parent));
        apply(nat_eq_symmetric(black_height(b), black_height(c)));
        apply(ctx_rb_left_red_up(parent, grandparent, d, Context::Right(grandparent, above, Color::Black, a, up2), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black));
        apply(frame_black_height_red(black_height(RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))));
        have black_height(b) == black_height(RbTree::Node(parent, cursor, Color::Red(), rb_reparent(c, parent), d));
        have ctx_rb(Context::Right(grandparent, above, Color::Black(), a, up2), frame_black_height(Color::Red(), black_height(RbTree::Node(parent, cursor, Color::Red(), rb_reparent(c, parent), d))), Color::Red()) == 1;
        apply(ctx_rb_right_frame(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2), black_height(RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)), Color::Black));
        close();
    }

    ensures rb_parent_consistent(plug(Context::Right(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(ctx_consistent_left_focus(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(ctx_consistent_left_sibling(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(ctx_consistent_left_up(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2), RbTree::Node(cursor, parent, Color::Red, b, c), 0));
        apply(rb_parent_consistent_node_left(cursor, parent, Color::Red, b, c, parent));
        apply(rb_parent_consistent_node_right(cursor, parent, Color::Red, b, c, parent));
        apply(rb_reparent_parent_consistent(c, cursor, parent));
        apply(rb_node_is_reflexive(cursor));
        apply(rb_node_is_reflexive(grandparent));
        apply(rb_parent_consistent_node(parent, cursor, Color::Red, rb_reparent(c, parent), d, cursor));
        apply(rb_parent_consistent_node(cursor, grandparent, Color::Red, b, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d), grandparent));
        apply(ctx_consistent_swap(Context::Right(grandparent, above, Color::Black, a, up2), parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, b, c), d, RbTree::Node(cursor, grandparent, Color::Red, b, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)), 0));
        apply(ctx_consistent_right_frame(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d), 0));
        apply(plug_parent_consistent_transport(Context::Right(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d), 0));
        close();
    }

    ensures rb_root_black(c) == 1 by {
        apply(is_rb_red_node_children_are_black(cursor, parent, b, c));
        apply(is_rb_red_node_right_child_is_black(cursor, parent, b, c));
        close();
    }
}

theorem plug_recolor_inorder(ctx: Context, tree: RbTree, color: Color) {
    ensures rb_inorder(plug(ctx, rb_recolor(tree, color))) == rb_inorder(plug(ctx, tree)) by {
        apply(rb_recolor_preserves_inorder(tree, color));
        apply(plug_inorder_transport(ctx, rb_recolor(tree, color), tree));
        close();
    }
}

theorem plug_insert_fix_recolor_inorder(ctx: Context, tree: RbTree) {
    ensures rb_inorder(plug(ctx, rb_insert_fix_recolor(tree)))
        == rb_inorder(plug(ctx, tree)) by {
        apply(rb_insert_fix_recolor_preserves_inorder(tree));
        apply(plug_inorder_transport(ctx, rb_insert_fix_recolor(tree), tree));
        close();
    }
}

theorem plug_insert_fix_outer_left_inorder(ctx: Context, tree: RbTree) {
    ensures rb_inorder(plug(ctx, rb_insert_fix_outer_left(tree)))
        == rb_inorder(plug(ctx, tree)) by {
        apply(rb_insert_fix_outer_left_preserves_inorder(tree));
        apply(plug_inorder_transport(ctx, rb_insert_fix_outer_left(tree), tree));
        close();
    }
}

theorem plug_insert_fix_outer_right_inorder(ctx: Context, tree: RbTree) {
    ensures rb_inorder(plug(ctx, rb_insert_fix_outer_right(tree)))
        == rb_inorder(plug(ctx, tree)) by {
        apply(rb_insert_fix_outer_right_preserves_inorder(tree));
        apply(plug_inorder_transport(ctx, rb_insert_fix_outer_right(tree), tree));
        close();
    }
}

theorem plug_insert_fix_inner_left_inorder(ctx: Context, tree: RbTree) {
    ensures rb_inorder(plug(ctx, rb_insert_fix_outer_left(rb_insert_fix_inner_left(tree))))
        == rb_inorder(plug(ctx, tree)) by {
        apply(plug_insert_fix_outer_left_inorder(ctx, rb_insert_fix_inner_left(tree)));
        apply(rb_insert_fix_inner_left_preserves_inorder(tree));
        apply(plug_inorder_transport(ctx, rb_insert_fix_inner_left(tree), tree));
        rewrite(rb_inorder(plug(ctx, rb_insert_fix_outer_left(rb_insert_fix_inner_left(tree)))), rb_inorder(plug(ctx, rb_insert_fix_inner_left(tree))));
        close();
    }
}

theorem plug_insert_fix_inner_right_inorder(ctx: Context, tree: RbTree) {
    ensures rb_inorder(plug(ctx, rb_insert_fix_outer_right(rb_insert_fix_inner_right(tree))))
        == rb_inorder(plug(ctx, tree)) by {
        apply(plug_insert_fix_outer_right_inorder(ctx, rb_insert_fix_inner_right(tree)));
        apply(rb_insert_fix_inner_right_preserves_inorder(tree));
        apply(plug_inorder_transport(ctx, rb_insert_fix_inner_right(tree), tree));
        rewrite(rb_inorder(plug(ctx, rb_insert_fix_outer_right(rb_insert_fix_inner_right(tree)))), rb_inorder(plug(ctx, rb_insert_fix_inner_right(tree))));
        close();
    }
}

spec enum Links {
    Leaf,
    Link(struct rb_node*, struct rb_node*, Links, Links),
}

function rb_links(tree: RbTree) -> Links
    decreases tree
{
    match tree {
        RbTree::Empty => Links::Leaf,
        RbTree::Node(node, parent, color, left, right) =>
            Links::Link(node, parent, rb_links(left), rb_links(right)),
    }
}

function links_consistent(links: Links, p: struct rb_node*) -> int32
    decreases links
{
    match links {
        Links::Leaf => 1,
        Links::Link(node, parent, left, right) =>
            if links_consistent(left, node) == 1 {
                if links_consistent(right, node) == 1 {
                    if rb_node_is(parent, p) == 1 { 1 } else { 0 }
                } else {
                    0
                }
            } else {
                0
            },
    }
}

theorem rb_parent_consistent_is_links_consistent(tree: RbTree, p: struct rb_node*) {
    ensures rb_parent_consistent(tree, p) == links_consistent(rb_links(tree), p) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_parent_consistent(RbTree::Empty, p));
                rewrite(rb_parent_consistent(RbTree::Empty, p), (1 as int32));
                reveal(rb_links(RbTree::Empty));
                rewrite(rb_links(RbTree::Empty), Links::Leaf());
                reveal(links_consistent(Links::Leaf, p));
                rewrite(links_consistent(Links::Leaf, p), (1 as int32));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(ih(left, node));
                apply(ih(right, node));
                reveal(rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p));
                rewrite(rb_parent_consistent(RbTree::Node(node, parent, color, left, right), p), ((if rb_parent_consistent(left, node) == 1 { (if rb_parent_consistent(right, node) == 1 { (if rb_node_is(parent, p) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                reveal(rb_links(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_links(RbTree::Node(node, parent, color, left, right)), Links::Link(node, parent, rb_links(left), rb_links(right)));
                reveal(links_consistent(
                    Links::Link(node, parent, rb_links(left), rb_links(right)), p));
                rewrite(links_consistent(
                    Links::Link(node, parent, rb_links(left), rb_links(right)), p), ((if links_consistent(rb_links(left), node) == 1 { (if links_consistent(rb_links(right), node) == 1 { (if rb_node_is(parent, p) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                rewrite(rb_parent_consistent(left, node), links_consistent(rb_links(left), node));
                rewrite(rb_parent_consistent(right, node), links_consistent(rb_links(right), node));
                close();
            }
        }
    }
}

theorem rb_links_recolor(tree: RbTree, color: Color) {
    ensures rb_links(rb_recolor(tree, color)) == rb_links(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor(RbTree::Empty, color));
                rewrite(rb_recolor(RbTree::Empty, color), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, old_color, left, right) => {
                reveal(rb_recolor(RbTree::Node(node, parent, old_color, left, right), color));
                rewrite(rb_recolor(RbTree::Node(node, parent, old_color, left, right), color), RbTree::Node(node, parent, color, left, right));
                reveal(rb_links(RbTree::Node(node, parent, color, left, right)));
                rewrite(rb_links(RbTree::Node(node, parent, color, left, right)), Links::Link(node, parent, rb_links(left), rb_links(right)));
                reveal(rb_links(RbTree::Node(node, parent, old_color, left, right)));
                rewrite(rb_links(RbTree::Node(node, parent, old_color, left, right)), Links::Link(node, parent, rb_links(left), rb_links(right)));
                close();
            }
        }
    }
}

theorem rb_links_recolor_left(tree: RbTree, color: Color) {
    ensures rb_links(rb_recolor_left(tree, color)) == rb_links(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor_left(RbTree::Empty, color));
                rewrite(rb_recolor_left(RbTree::Empty, color), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, old_color, left, right) => {
                apply(rb_links_recolor(left, color));
                reveal(rb_recolor_left(RbTree::Node(node, parent, old_color, left, right), color));
                rewrite(rb_recolor_left(RbTree::Node(node, parent, old_color, left, right), color), RbTree::Node(node, parent, old_color, rb_recolor(left, color), right));
                reveal(rb_links(RbTree::Node(node, parent, old_color,
                    rb_recolor(left, color), right)));
                rewrite(rb_links(RbTree::Node(node, parent, old_color,
                    rb_recolor(left, color), right)), Links::Link(node, parent, rb_links(rb_recolor(left, color)), rb_links(right)));
                reveal(rb_links(RbTree::Node(node, parent, old_color, left, right)));
                rewrite(rb_links(RbTree::Node(node, parent, old_color, left, right)), Links::Link(node, parent, rb_links(left), rb_links(right)));
                rewrite(rb_links(rb_recolor(left, color)), rb_links(left));
                close();
            }
        }
    }
}

theorem rb_links_recolor_right(tree: RbTree, color: Color) {
    ensures rb_links(rb_recolor_right(tree, color)) == rb_links(tree) by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => {
                reveal(rb_recolor_right(RbTree::Empty, color));
                rewrite(rb_recolor_right(RbTree::Empty, color), RbTree::Empty());
                close();
            }
            RbTree::Node(node, parent, old_color, left, right) => {
                apply(rb_links_recolor(right, color));
                reveal(rb_recolor_right(RbTree::Node(node, parent, old_color, left, right), color));
                rewrite(rb_recolor_right(RbTree::Node(node, parent, old_color, left, right), color), RbTree::Node(node, parent, old_color, left, rb_recolor(right, color)));
                reveal(rb_links(RbTree::Node(node, parent, old_color, left,
                    rb_recolor(right, color))));
                rewrite(rb_links(RbTree::Node(node, parent, old_color, left,
                    rb_recolor(right, color))), Links::Link(node, parent, rb_links(left), rb_links(rb_recolor(right, color))));
                reveal(rb_links(RbTree::Node(node, parent, old_color, left, right)));
                rewrite(rb_links(RbTree::Node(node, parent, old_color, left, right)), Links::Link(node, parent, rb_links(left), rb_links(right)));
                rewrite(rb_links(rb_recolor(right, color)), rb_links(right));
                close();
            }
        }
    }
}

theorem rb_links_insert_fix_recolor(tree: RbTree) {
    ensures rb_links(rb_insert_fix_recolor(tree)) == rb_links(tree) by {
        apply(rb_links_recolor(
            rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black), Color::Red));
        apply(rb_links_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black));
        apply(rb_links_recolor_right(tree, Color::Black));
        reveal(rb_insert_fix_recolor(tree));
        rewrite(rb_insert_fix_recolor(tree), rb_recolor(rb_recolor_left(rb_recolor_right(tree, Color::Black()), Color::Black()), Color::Red()));
        rewrite(rb_links(rb_recolor(
            rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black), Color::Red)), rb_links(rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black)));
        rewrite(rb_links(rb_recolor_left(rb_recolor_right(tree, Color::Black), Color::Black)), rb_links(rb_recolor_right(tree, Color::Black)));
        rewrite(rb_links(rb_recolor_right(tree, Color::Black)), rb_links(tree));
        close();
    }
}

theorem plug_links_transport(ctx: Context, a: RbTree, b: RbTree) {
    requires rb_links(a) == rb_links(b);

    ensures rb_links(plug(ctx, a)) == rb_links(plug(ctx, b)) by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(plug(Context::Top, a));
                rewrite(plug(Context::Top, a), a);
                reveal(plug(Context::Top, b));
                rewrite(plug(Context::Top, b), b);
                close();
            }
            Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                have rb_links(RbTree::Node(identity, grandparent, color, a, sibling_model))
                    == rb_links(RbTree::Node(identity, grandparent, color, b, sibling_model)) by {
                    reveal(rb_links(RbTree::Node(identity, grandparent, color, a, sibling_model)));
                    rewrite(rb_links(RbTree::Node(identity, grandparent, color, a, sibling_model)), Links::Link(identity, grandparent, rb_links(a), rb_links(sibling_model)));
                    reveal(rb_links(RbTree::Node(identity, grandparent, color, b, sibling_model)));
                    rewrite(rb_links(RbTree::Node(identity, grandparent, color, b, sibling_model)), Links::Link(identity, grandparent, rb_links(b), rb_links(sibling_model)));
                    rewrite(rb_links(a), rb_links(b));
                    close();
                }
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, a, sibling_model),
                    RbTree::Node(identity, grandparent, color, b, sibling_model)));
                reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    a));
                rewrite(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    a), plug(up_model, RbTree::Node(identity, grandparent, color, a, sibling_model)));
                reveal(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    b));
                rewrite(plug(Context::Left(identity, grandparent, color, sibling_model, up_model),
                    b), plug(up_model, RbTree::Node(identity, grandparent, color, b, sibling_model)));
                close();
            }
            Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                have rb_links(RbTree::Node(identity, grandparent, color, sibling_model, a))
                    == rb_links(RbTree::Node(identity, grandparent, color, sibling_model, b)) by {
                    reveal(rb_links(RbTree::Node(identity, grandparent, color, sibling_model, a)));
                    rewrite(rb_links(RbTree::Node(identity, grandparent, color, sibling_model, a)), Links::Link(identity, grandparent, rb_links(sibling_model), rb_links(a)));
                    reveal(rb_links(RbTree::Node(identity, grandparent, color, sibling_model, b)));
                    rewrite(rb_links(RbTree::Node(identity, grandparent, color, sibling_model, b)), Links::Link(identity, grandparent, rb_links(sibling_model), rb_links(b)));
                    rewrite(rb_links(a), rb_links(b));
                    close();
                }
                apply(ih(up_model,
                    RbTree::Node(identity, grandparent, color, sibling_model, a),
                    RbTree::Node(identity, grandparent, color, sibling_model, b)));
                reveal(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    a));
                rewrite(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    a), plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, a)));
                reveal(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    b));
                rewrite(plug(Context::Right(identity, grandparent, color, sibling_model, up_model),
                    b), plug(up_model, RbTree::Node(identity, grandparent, color, sibling_model, b)));
                close();
            }
        }
    }
}

theorem plug_parent_consistent_links(ctx: Context, a: RbTree, b: RbTree, p: struct rb_node*) {
    requires rb_links(a) == rb_links(b);

    ensures rb_parent_consistent(plug(ctx, a), p) == rb_parent_consistent(plug(ctx, b), p) by {
        apply(plug_links_transport(ctx, a, b));
        apply(rb_parent_consistent_is_links_consistent(plug(ctx, a), p));
        apply(rb_parent_consistent_is_links_consistent(plug(ctx, b), p));
        rewrite(rb_parent_consistent(plug(ctx, a), p), links_consistent(rb_links(plug(ctx, a)), p));
        rewrite(rb_parent_consistent(plug(ctx, b), p), links_consistent(rb_links(plug(ctx, b)), p));
        rewrite(rb_links(plug(ctx, a)), rb_links(plug(ctx, b)));
        close();
    }
}

theorem plug_insert_fix_recolor_parent_consistent(ctx: Context, tree: RbTree,
                                                  p: struct rb_node*) {
    ensures rb_parent_consistent(plug(ctx, rb_insert_fix_recolor(tree)), p)
        == rb_parent_consistent(plug(ctx, tree), p) by {
        apply(rb_links_insert_fix_recolor(tree));
        apply(plug_parent_consistent_links(ctx, rb_insert_fix_recolor(tree), tree, p));
        close();
    }
}

theorem rb_parent_is_node_parent(node: struct rb_node*, parent: struct rb_node*, color: Color,
                                 left: RbTree, right: RbTree, p: struct rb_node*) {
    requires rb_parent_is(RbTree::Node(node, parent, color, left, right), p) == 1;

    ensures parent == p;
}

theorem rb_parent_is_node_of(node: struct rb_node*, parent: struct rb_node*, color: Color,
                             left: RbTree, right: RbTree) {
    ensures rb_parent_is(RbTree::Node(node, parent, color, left, right), parent) == 1 by {
        reveal(rb_parent_is(RbTree::Node(node, parent, color, left, right), parent));
        rewrite(rb_parent_is(RbTree::Node(node, parent, color, left, right), parent), ((if parent == parent { 1 } else { 0 }) as int32));
        close();
    }
}

theorem node_color_ok_red_right_focus_is_black(color: Color, left_color: Color) {
    requires node_color_ok(color, left_color, Color::Red) == 1;

    ensures color == Color::Black by {
        let ih = induct(color);
        match color {
            Color::Black => {
                close();
            }
            Color::Red => {
                apply(node_color_ok_red_right(left_color, Color::Red));
                apply(color_black_red());
                have color_black(Color::Red) != 1;
                close();
            }
        }
    }
}

theorem ctx_rb_left_red_focus_black(identity: struct rb_node*, grandparent: struct rb_node*,
                                    color: Color, sibling_model: RbTree, up_model: Context,
                                    bh: Nat) {
    requires ctx_rb(Context::Left(identity, grandparent, color, sibling_model, up_model),
        bh, Color::Red) == 1;

    ensures color == Color::Black by {
        apply(ctx_rb_left_colors(identity, grandparent, color, sibling_model, up_model,
            bh, Color::Red));
        apply(node_color_ok_red_focus_is_black(color, rb_color(sibling_model)));
        close();
    }
}

theorem ctx_rb_right_red_focus_black(identity: struct rb_node*, grandparent: struct rb_node*,
                                     color: Color, sibling_model: RbTree, up_model: Context,
                                     bh: Nat) {
    requires ctx_rb(Context::Right(identity, grandparent, color, sibling_model, up_model),
        bh, Color::Red) == 1;

    ensures color == Color::Black by {
        apply(ctx_rb_right_colors(identity, grandparent, color, sibling_model, up_model,
            bh, Color::Red));
        apply(node_color_ok_red_right_focus_is_black(color, rb_color(sibling_model)));
        close();
    }
}

theorem ctx_insert_case1_left_step(above: struct rb_node*, grandparent: struct rb_node*,
                                   parent: struct rb_node*, uncle: struct rb_node*,
                                   a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires almost_rb_insert(RbTree::Node(parent, grandparent, Color::Red, a, b)) == 1;
    requires ctx_rb(Context::Left(grandparent, above, Color::Black,
        RbTree::Node(uncle, grandparent, Color::Red, c, d), up2),
        black_height(a), Color::Red) == 1;

    ensures is_rb(RbTree::Node(grandparent, above, Color::Red,
        RbTree::Node(parent, grandparent, Color::Black, a, b),
        RbTree::Node(uncle, grandparent, Color::Black, c, d))) == 1 by {
        apply(ctx_insert_case1_left(above, grandparent, parent, uncle, a, b, c, d, up2));
        apply(rb_insert_fix_recolor_shape(grandparent, above, parent, uncle, a, b, c, d));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a, b),
                    RbTree::Node(uncle, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(parent, grandparent, Color::Black, a, b),
                    RbTree::Node(uncle, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        close();
    }

    ensures ctx_almost_rb_insert(up2, black_height(RbTree::Node(grandparent, above, Color::Red,
        RbTree::Node(parent, grandparent, Color::Black, a, b),
        RbTree::Node(uncle, grandparent, Color::Black, c, d)))) == 1 by {
        apply(ctx_insert_case1_left(above, grandparent, parent, uncle, a, b, c, d, up2));
        apply(rb_insert_fix_recolor_shape(grandparent, above, parent, uncle, a, b, c, d));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a, b),
                    RbTree::Node(uncle, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(parent, grandparent, Color::Black, a, b),
                    RbTree::Node(uncle, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        rewrite(black_height(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d)))), Nat::Succ(black_height(a)));
        close();
    }

    ensures rb_inorder(plug(up2, RbTree::Node(grandparent, above, Color::Red,
            RbTree::Node(parent, grandparent, Color::Black, a, b),
            RbTree::Node(uncle, grandparent, Color::Black, c, d))))
        == rb_inorder(plug(Context::Left(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, c, d), up2),
            RbTree::Node(parent, grandparent, Color::Red, a, b))) by {
        apply(rb_insert_fix_recolor_shape(grandparent, above, parent, uncle, a, b, c, d));
        apply(plug_insert_fix_recolor_inorder(up2, RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(parent, grandparent, Color::Red, a, b),
            RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        apply(plug_left_frame(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, c, d), up2,
            RbTree::Node(parent, grandparent, Color::Red, a, b)));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a, b),
                    RbTree::Node(uncle, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(parent, grandparent, Color::Black, a, b),
                    RbTree::Node(uncle, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        rewrite(plug(Context::Left(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, c, d), up2),
                RbTree::Node(parent, grandparent, Color::Red, a, b)), plug(up2, RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        close();
    }

    ensures rb_parent_consistent(plug(up2, RbTree::Node(grandparent, above, Color::Red,
            RbTree::Node(parent, grandparent, Color::Black, a, b),
            RbTree::Node(uncle, grandparent, Color::Black, c, d))), 0)
        == rb_parent_consistent(plug(Context::Left(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, c, d), up2),
            RbTree::Node(parent, grandparent, Color::Red, a, b)), 0) by {
        apply(rb_insert_fix_recolor_shape(grandparent, above, parent, uncle, a, b, c, d));
        apply(plug_insert_fix_recolor_parent_consistent(up2,
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d)), 0));
        apply(plug_left_frame(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, c, d), up2,
            RbTree::Node(parent, grandparent, Color::Red, a, b)));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(parent, grandparent, Color::Red, a, b),
                    RbTree::Node(uncle, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(parent, grandparent, Color::Black, a, b),
                    RbTree::Node(uncle, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(parent, grandparent, Color::Black, a, b),
                RbTree::Node(uncle, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        rewrite(plug(Context::Left(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, c, d), up2),
                RbTree::Node(parent, grandparent, Color::Red, a, b)), plug(up2, RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(parent, grandparent, Color::Red, a, b),
                RbTree::Node(uncle, grandparent, Color::Red, c, d))));
        close();
    }
}

theorem ctx_insert_case1_right_step(above: struct rb_node*, grandparent: struct rb_node*,
                                    parent: struct rb_node*, uncle: struct rb_node*,
                                    a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires almost_rb_insert(RbTree::Node(parent, grandparent, Color::Red, c, d)) == 1;
    requires ctx_rb(Context::Right(grandparent, above, Color::Black,
        RbTree::Node(uncle, grandparent, Color::Red, a, b), up2),
        black_height(c), Color::Red) == 1;

    ensures is_rb(RbTree::Node(grandparent, above, Color::Red,
        RbTree::Node(uncle, grandparent, Color::Black, a, b),
        RbTree::Node(parent, grandparent, Color::Black, c, d))) == 1 by {
        apply(ctx_insert_case1_right(above, grandparent, parent, uncle, a, b, c, d, up2));
        apply(rb_insert_fix_recolor_shape(grandparent, above, uncle, parent, a, b, c, d));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(uncle, grandparent, Color::Red, a, b),
                    RbTree::Node(parent, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(uncle, grandparent, Color::Black, a, b),
                    RbTree::Node(parent, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))));
        close();
    }

    ensures ctx_almost_rb_insert(up2, black_height(RbTree::Node(grandparent, above, Color::Red,
        RbTree::Node(uncle, grandparent, Color::Black, a, b),
        RbTree::Node(parent, grandparent, Color::Black, c, d)))) == 1 by {
        apply(ctx_insert_case1_right(above, grandparent, parent, uncle, a, b, c, d, up2));
        apply(rb_insert_fix_recolor_shape(grandparent, above, uncle, parent, a, b, c, d));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(uncle, grandparent, Color::Red, a, b),
                    RbTree::Node(parent, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(uncle, grandparent, Color::Black, a, b),
                    RbTree::Node(parent, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))));
        rewrite(black_height(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d)))), Nat::Succ(black_height(a)));
        apply(ctx_rb_right_height(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b), up2,
            black_height(c), Color::Red));
        apply(black_height_red_node(uncle, grandparent, a, b));
        have black_height(a) == black_height(c) by {
            rewrite(black_height(a), black_height(RbTree::Node(uncle, grandparent, Color::Red, a, b)));
            close();
        }
        rewrite(black_height(a), black_height(c));
        close();
    }

    ensures rb_inorder(plug(up2, RbTree::Node(grandparent, above, Color::Red,
            RbTree::Node(uncle, grandparent, Color::Black, a, b),
            RbTree::Node(parent, grandparent, Color::Black, c, d))))
        == rb_inorder(plug(Context::Right(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b), up2),
            RbTree::Node(parent, grandparent, Color::Red, c, d))) by {
        apply(rb_insert_fix_recolor_shape(grandparent, above, uncle, parent, a, b, c, d));
        apply(plug_insert_fix_recolor_inorder(up2, RbTree::Node(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b),
            RbTree::Node(parent, grandparent, Color::Red, c, d))));
        apply(plug_right_frame(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b), up2,
            RbTree::Node(parent, grandparent, Color::Red, c, d)));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(uncle, grandparent, Color::Red, a, b),
                    RbTree::Node(parent, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(uncle, grandparent, Color::Black, a, b),
                    RbTree::Node(parent, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))));
        rewrite(plug(Context::Right(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b), up2),
                RbTree::Node(parent, grandparent, Color::Red, c, d)), plug(up2, RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))));
        close();
    }

    ensures rb_parent_consistent(plug(up2, RbTree::Node(grandparent, above, Color::Red,
            RbTree::Node(uncle, grandparent, Color::Black, a, b),
            RbTree::Node(parent, grandparent, Color::Black, c, d))), 0)
        == rb_parent_consistent(plug(Context::Right(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b), up2),
            RbTree::Node(parent, grandparent, Color::Red, c, d)), 0) by {
        apply(rb_insert_fix_recolor_shape(grandparent, above, uncle, parent, a, b, c, d));
        apply(plug_insert_fix_recolor_parent_consistent(up2,
            RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d)), 0));
        apply(plug_right_frame(grandparent, above, Color::Black,
            RbTree::Node(uncle, grandparent, Color::Red, a, b), up2,
            RbTree::Node(parent, grandparent, Color::Red, c, d)));
        have RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d))
            == rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))) by {
            rewrite(rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                    RbTree::Node(uncle, grandparent, Color::Red, a, b),
                    RbTree::Node(parent, grandparent, Color::Red, c, d))), RbTree::Node(grandparent, above, Color::Red,
                    RbTree::Node(uncle, grandparent, Color::Black, a, b),
                    RbTree::Node(parent, grandparent, Color::Black, c, d)));
            close();
        }
        rewrite(RbTree::Node(grandparent, above, Color::Red,
                RbTree::Node(uncle, grandparent, Color::Black, a, b),
                RbTree::Node(parent, grandparent, Color::Black, c, d)), rb_insert_fix_recolor(RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))));
        rewrite(plug(Context::Right(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b), up2),
                RbTree::Node(parent, grandparent, Color::Red, c, d)), plug(up2, RbTree::Node(grandparent, above, Color::Black,
                RbTree::Node(uncle, grandparent, Color::Red, a, b),
                RbTree::Node(parent, grandparent, Color::Red, c, d))));
        close();
    }
}

theorem ctx_insert_case3_left_step(above: struct rb_node*, grandparent: struct rb_node*,
                                   parent: struct rb_node*, cursor: struct rb_node*,
                                   a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, a, b)) == 1;
    requires rb_root_black(d) == 1;
    requires ctx_rb(Context::Left(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), black_height(RbTree::Node(cursor, parent, Color::Red, a, b)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Left(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, a, b)), 0) == 1;

    ensures rb_inorder(plug(Context::Left(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(cursor, parent, Color::Red, a, b)))
        == rb_inorder(plug(Context::Left(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, a, b))) by {
        apply(plug_left_frame(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2, RbTree::Node(cursor, parent, Color::Red, a, b)));
        apply(rb_insert_fix_outer_left_shape(grandparent, above, parent, cursor, a, b, c, d));
        apply(plug_insert_fix_outer_left_inorder(up2, RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, a, b), c), d)));
        apply(plug_left_in_left(above, grandparent, parent, Color::Black, Color::Red, c, d, up2, RbTree::Node(cursor, parent, Color::Red, a, b)));
        rewrite(plug(Context::Left(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(cursor, parent, Color::Red, a, b)), plug(up2, RbTree::Node(parent, above, Color::Black, RbTree::Node(cursor, parent, Color::Red, a, b), RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d))));
        rewrite(plug(Context::Left(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, a, b)), plug(up2, RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, a, b), c), d)));
        rewrite(RbTree::Node(parent, above, Color::Black, RbTree::Node(cursor, parent, Color::Red, a, b), RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d)), rb_insert_fix_outer_left(RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, a, b), c), d)));
        close();
    }

    ensures is_rb_root(plug(Context::Left(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(cursor, parent, Color::Red, a, b))) == 1 by {
        apply(black_height_red_node(cursor, parent, a, b));
        have ctx_rb(Context::Left(parent, grandparent, Color::Red(), c, Context::Left(grandparent, above, Color::Black(), d, up2)), black_height(a), Color::Black()) == 1;
        apply(ctx_insert_case3_left(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(plug_left_frame(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2, RbTree::Node(cursor, parent, Color::Red, a, b)));
        apply(rb_insert_fix_outer_left_shape(grandparent, above, parent, cursor, a, b, c, d));
        rewrite(plug(Context::Left(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(cursor, parent, Color::Red, a, b)), plug(up2, RbTree::Node(parent, above, Color::Black, RbTree::Node(cursor, parent, Color::Red, a, b), RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d))));
        rewrite(RbTree::Node(parent, above, Color::Black, RbTree::Node(cursor, parent, Color::Red, a, b), RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d)), rb_insert_fix_outer_left(RbTree::Node(grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, a, b), c), d)));
        close();
    }

    ensures rb_parent_consistent(plug(Context::Left(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(cursor, parent, Color::Red, a, b)), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Left(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, a, b), 0));
        apply(ctx_consistent_left_focus(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2), RbTree::Node(cursor, parent, Color::Red, a, b), 0));
        apply(ctx_consistent_left_sibling(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2), RbTree::Node(cursor, parent, Color::Red, a, b), 0));
        apply(ctx_consistent_left_up(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2), RbTree::Node(cursor, parent, Color::Red, a, b), 0));
        apply(ctx_consistent_left_sibling(grandparent, above, Color::Black, d, up2, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, a, b), c), 0));
        apply(ctx_consistent_left_up(grandparent, above, Color::Black, d, up2, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, a, b), c), 0));
        apply(rb_reparent_parent_consistent(c, parent, grandparent));
        apply(rb_node_is_reflexive(parent));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d, parent));
        apply(rb_parent_consistent_node(parent, above, Color::Black, RbTree::Node(cursor, parent, Color::Red, a, b), RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), above));
        apply(ctx_consistent_swap(up2, grandparent, above, Color::Black, RbTree::Node(parent, grandparent, Color::Red, RbTree::Node(cursor, parent, Color::Red, a, b), c), d, RbTree::Node(parent, above, Color::Black, RbTree::Node(cursor, parent, Color::Red, a, b), RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d)), 0));
        apply(ctx_consistent_left_frame(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2, RbTree::Node(cursor, parent, Color::Red, a, b), 0));
        apply(plug_parent_consistent_transport(Context::Left(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(cursor, parent, Color::Red, a, b), 0));
        close();
    }

    ensures rb_root_black(c) == 1 by {
        apply(ctx_rb_left_colors(parent, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2), black_height(RbTree::Node(cursor, parent, Color::Red, a, b)), Color::Black));
        apply(node_color_ok_red_right(Color::Black, rb_color(c)));
        apply(rb_root_black_is_color_black(c));
        rewrite(rb_root_black(c), color_black(rb_color(c)));
        close();
    }
}

theorem ctx_insert_case3_right_step(above: struct rb_node*, grandparent: struct rb_node*,
                                   parent: struct rb_node*, cursor: struct rb_node*,
                                   a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, c, d)) == 1;
    requires rb_root_black(a) == 1;
    requires ctx_rb(Context::Right(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), black_height(RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Right(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, c, d)), 0) == 1;

    ensures rb_inorder(plug(Context::Right(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(cursor, parent, Color::Red, c, d)))
        == rb_inorder(plug(Context::Right(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, c, d))) by {
        apply(plug_right_frame(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2, RbTree::Node(cursor, parent, Color::Red, c, d)));
        apply(rb_insert_fix_outer_right_shape(grandparent, above, parent, cursor, a, b, c, d));
        apply(plug_insert_fix_outer_right_inorder(up2, RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, b, RbTree::Node(cursor, parent, Color::Red, c, d)))));
        apply(plug_right_in_right(above, grandparent, parent, Color::Black, Color::Red, b, a, up2, RbTree::Node(cursor, parent, Color::Red, c, d)));
        rewrite(plug(Context::Right(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(cursor, parent, Color::Red, c, d)), plug(up2, RbTree::Node(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red, c, d))));
        rewrite(plug(Context::Right(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, c, d)), plug(up2, RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, b, RbTree::Node(cursor, parent, Color::Red, c, d)))));
        rewrite(RbTree::Node(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red, c, d)), rb_insert_fix_outer_right(RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, b, RbTree::Node(cursor, parent, Color::Red, c, d)))));
        close();
    }

    ensures is_rb_root(plug(Context::Right(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(cursor, parent, Color::Red, c, d))) == 1 by {
        apply(black_height_red_node(cursor, parent, c, d));
        have ctx_rb(Context::Right(parent, grandparent, Color::Red(), b, Context::Right(grandparent, above, Color::Black(), a, up2)), black_height(c), Color::Black()) == 1;
        apply(ctx_insert_case3_right(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(plug_right_frame(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2, RbTree::Node(cursor, parent, Color::Red, c, d)));
        apply(rb_insert_fix_outer_right_shape(grandparent, above, parent, cursor, a, b, c, d));
        rewrite(plug(Context::Right(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(cursor, parent, Color::Red, c, d)), plug(up2, RbTree::Node(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red, c, d))));
        rewrite(RbTree::Node(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red, c, d)), rb_insert_fix_outer_right(RbTree::Node(grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, b, RbTree::Node(cursor, parent, Color::Red, c, d)))));
        close();
    }

    ensures rb_parent_consistent(plug(Context::Right(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(cursor, parent, Color::Red, c, d)), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Right(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, c, d), 0));
        apply(ctx_consistent_right_focus(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2), RbTree::Node(cursor, parent, Color::Red, c, d), 0));
        apply(ctx_consistent_right_sibling(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2), RbTree::Node(cursor, parent, Color::Red, c, d), 0));
        apply(ctx_consistent_right_up(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2), RbTree::Node(cursor, parent, Color::Red, c, d), 0));
        apply(ctx_consistent_right_sibling(grandparent, above, Color::Black, a, up2, RbTree::Node(parent, grandparent, Color::Red, b, RbTree::Node(cursor, parent, Color::Red, c, d)), 0));
        apply(ctx_consistent_right_up(grandparent, above, Color::Black, a, up2, RbTree::Node(parent, grandparent, Color::Red, b, RbTree::Node(cursor, parent, Color::Red, c, d)), 0));
        apply(rb_reparent_parent_consistent(b, parent, grandparent));
        apply(rb_node_is_reflexive(parent));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent), parent));
        apply(rb_parent_consistent_node(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red, c, d), above));
        apply(ctx_consistent_swap(up2, grandparent, above, Color::Black, a, RbTree::Node(parent, grandparent, Color::Red, b, RbTree::Node(cursor, parent, Color::Red, c, d)), RbTree::Node(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(cursor, parent, Color::Red, c, d)), 0));
        apply(ctx_consistent_right_frame(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2, RbTree::Node(cursor, parent, Color::Red, c, d), 0));
        apply(plug_parent_consistent_transport(Context::Right(parent, above, Color::Black, RbTree::Node(grandparent, parent, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(cursor, parent, Color::Red, c, d), 0));
        close();
    }

    ensures rb_root_black(b) == 1 by {
        apply(ctx_rb_right_colors(parent, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2), black_height(RbTree::Node(cursor, parent, Color::Red, c, d)), Color::Black));
        apply(node_color_ok_red_left(rb_color(b), Color::Black));
        apply(rb_root_black_is_color_black(b));
        rewrite(rb_root_black(b), color_black(rb_color(b)));
        close();
    }
}

theorem ctx_insert_case2_left_exit_step(above: struct rb_node*, grandparent: struct rb_node*,
                                        parent: struct rb_node*, cursor: struct rb_node*,
                                        a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, b, c)) == 1;
    requires rb_root_black(d) == 1;
    requires ctx_rb(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, b, c)), 0) == 1;

    ensures rb_inorder(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d))))
        == rb_inorder(plug(Context::Right(parent, grandparent, Color::Red, a, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(cursor, parent, Color::Red, b, c))) by {
        apply(ctx_insert_case2_left_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_left_step(above, grandparent, cursor, parent, a, rb_reparent(b, parent), c, d, up2));
        apply(plug_left_frame(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d), up2, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))));
        rewrite(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d))), plug(Context::Left(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))));
        rewrite(rb_inorder(plug(Context::Left(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)))), rb_inorder(plug(Context::Left(cursor, grandparent, Color::Red, c, Context::Left(grandparent, above, Color::Black, d, up2)), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)))));
        close();
    }

    ensures is_rb_root(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d)))) == 1 by {
        apply(ctx_insert_case2_left_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_left_step(above, grandparent, cursor, parent, a, rb_reparent(b, parent), c, d, up2));
        apply(plug_left_frame(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d), up2, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))));
        rewrite(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d))), plug(Context::Left(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))));
        close();
    }

    ensures rb_parent_consistent(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d))), 0) == 1 by {
        apply(ctx_insert_case2_left_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_left_step(above, grandparent, cursor, parent, a, rb_reparent(b, parent), c, d, up2));
        apply(plug_left_frame(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d), up2, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))));
        rewrite(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent)), RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d))), plug(Context::Left(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, rb_reparent(c, grandparent), d), up2), RbTree::Node(parent, cursor, Color::Red, a, rb_reparent(b, parent))));
        close();
    }

    ensures rb_root_black(b) == 1 by {
        apply(ctx_insert_case2_left_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        close();
    }

    ensures rb_root_black(c) == 1 by {
        apply(ctx_insert_case2_left_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_left_step(above, grandparent, cursor, parent, a, rb_reparent(b, parent), c, d, up2));
        close();
    }
}

theorem ctx_insert_case2_right_exit_step(above: struct rb_node*, grandparent: struct rb_node*,
                                         parent: struct rb_node*, cursor: struct rb_node*,
                                         a: RbTree, b: RbTree, c: RbTree, d: RbTree, up2: Context) {
    requires is_rb(RbTree::Node(cursor, parent, Color::Red, b, c)) == 1;
    requires rb_root_black(a) == 1;
    requires ctx_rb(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), black_height(RbTree::Node(cursor, parent, Color::Red, b, c)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, b, c)), 0) == 1;

    ensures rb_inorder(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))))
        == rb_inorder(plug(Context::Left(parent, grandparent, Color::Red, d, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(cursor, parent, Color::Red, b, c))) by {
        apply(ctx_insert_case2_right_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_right_step(above, grandparent, cursor, parent, a, b, rb_reparent(c, parent), d, up2));
        apply(plug_right_frame(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), up2, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        rewrite(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), plug(Context::Right(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        rewrite(rb_inorder(plug(Context::Right(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), rb_inorder(plug(Context::Right(cursor, grandparent, Color::Red, b, Context::Right(grandparent, above, Color::Black, a, up2)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))));
        close();
    }

    ensures is_rb_root(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)))) == 1 by {
        apply(ctx_insert_case2_right_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_right_step(above, grandparent, cursor, parent, a, b, rb_reparent(c, parent), d, up2));
        apply(plug_right_frame(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), up2, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        rewrite(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), plug(Context::Right(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        close();
    }

    ensures rb_parent_consistent(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), 0) == 1 by {
        apply(ctx_insert_case2_right_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_right_step(above, grandparent, cursor, parent, a, b, rb_reparent(c, parent), d, up2));
        apply(plug_right_frame(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), up2, RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        rewrite(plug(up2, RbTree::Node(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d))), plug(Context::Right(cursor, above, Color::Black, RbTree::Node(grandparent, cursor, Color::Red, a, rb_reparent(b, grandparent)), up2), RbTree::Node(parent, cursor, Color::Red, rb_reparent(c, parent), d)));
        close();
    }

    ensures rb_root_black(c) == 1 by {
        apply(ctx_insert_case2_right_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        close();
    }

    ensures rb_root_black(b) == 1 by {
        apply(ctx_insert_case2_right_step(above, grandparent, parent, cursor, a, b, c, d, up2));
        apply(ctx_insert_case3_right_step(above, grandparent, cursor, parent, a, b, rb_reparent(c, parent), d, up2));
        close();
    }
}

theorem rb_inorder_node_congruence(node: struct rb_node*, parent: struct rb_node*,
                                   left_color: Color, right_color: Color,
                                   left1: RbTree, left2: RbTree,
                                   right1: RbTree, right2: RbTree) {
    requires rb_inorder(left1) == rb_inorder(left2);
    requires rb_inorder(right1) == rb_inorder(right2);

    ensures rb_inorder(RbTree::Node(node, parent, left_color, left1, right1))
        == rb_inorder(RbTree::Node(node, parent, right_color, left2, right2)) by {
        apply(rb_inorder_node_splits(node, parent, left_color, left1, right1));
        apply(rb_inorder_node_splits(node, parent, right_color, left2, right2));
        rewrite(rb_inorder(RbTree::Node(node, parent, left_color, left1, right1)), list::append(rb_inorder(left1),
                List::Cons(node, rb_inorder(right1))));
        rewrite(rb_inorder(RbTree::Node(node, parent, right_color, left2, right2)), list::append(rb_inorder(left2),
                List::Cons(node, rb_inorder(right2))));
        rewrite(rb_inorder(left1), rb_inorder(left2));
        rewrite(rb_inorder(right1), rb_inorder(right2));
        close();
    }
}

theorem ctx_rb_black_focus(ctx: Context, bh: Nat, focus_color: Color) {
    requires ctx_rb(ctx, bh, focus_color) == 1;

    ensures ctx_rb(ctx, bh, Color::Black) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(color_black_black());
                apply(ctx_rb_top_frame(bh, Color::Black));
                close();
            }
            Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_rb_left_sibling(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(ctx_rb_left_height(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(ctx_rb_left_colors(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(ctx_rb_left_up(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(node_color_ok_weaken_left(color, focus_color, rb_color(sibling_model)));
                apply(ctx_rb_left_frame(identity, grandparent, color, sibling_model,
                    up_model, bh, Color::Black));
                close();
            }
            Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                apply(ctx_rb_right_sibling(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(ctx_rb_right_height(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(ctx_rb_right_colors(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(ctx_rb_right_up(identity, grandparent, color, sibling_model,
                    up_model, bh, focus_color));
                apply(node_color_ok_weaken_right(color, rb_color(sibling_model), focus_color));
                apply(ctx_rb_right_frame(identity, grandparent, color, sibling_model,
                    up_model, bh, Color::Black));
                close();
            }
        }
    }
}

// The black sibling of an erase cursor whose children are both black, made
// red: what `rb_set_parent_color(sibling, parent, RB_RED)` leaves in case 2.
theorem ctx_erase_case2_left_sibling(parent: struct rb_node*, sibling: struct rb_node*,
                                     cursor_bh: Nat, sl: RbTree, sr: RbTree) {
    requires is_rb(RbTree::Node(sibling, parent, Color::Black, sl, sr)) == 1;
    requires Nat::Succ(cursor_bh)
        == black_height(RbTree::Node(sibling, parent, Color::Black, sl, sr));
    requires rb_root_black(sl) == 1;
    requires rb_root_black(sr) == 1;

    ensures is_rb(RbTree::Node(sibling, parent, Color::Red, sl, sr)) == 1 by {
        apply(is_rb_node_left(sibling, parent, Color::Black, sl, sr));
        apply(is_rb_node_right(sibling, parent, Color::Black, sl, sr));
        apply(is_rb_node_black_heights(sibling, parent, Color::Black, sl, sr));
        apply(is_rb_red_node(sibling, parent, sl, sr));
        close();
    }

    ensures cursor_bh == black_height(RbTree::Node(sibling, parent, Color::Red, sl, sr)) by {
        apply(black_height_black_node(sibling, parent, sl, sr));
        apply(black_height_red_node(sibling, parent, sl, sr));
        rewrite(black_height(RbTree::Node(sibling, parent, Color::Red, sl, sr)), black_height(sl));
        close();
    }
}

theorem ctx_erase_case2_left_red_exit(above: struct rb_node*, parent: struct rb_node*,
                                     sibling: struct rb_node*, t: RbTree, sl: RbTree,
                                     sr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Left(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), Nat::Succ(black_height(t)), Color::Black) == 1;
    requires rb_root_black(sl) == 1;
    requires rb_root_black(sr) == 1;
    requires rb_parent_consistent(plug(Context::Left(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))))
        == rb_inorder(plug(Context::Left(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t)) by {
        apply(plug_left_frame(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t));
        apply(rb_inorder_node_congruence(sibling, parent, Color::Red, Color::Black,
            sl, sl, sr, sr));
        apply(rb_inorder_node_congruence(parent, above, Color::Black, Color::Red, t, t, RbTree::Node(sibling, parent, Color::Red, sl, sr), RbTree::Node(sibling, parent, Color::Black, sl, sr)));
        apply(plug_inorder_transport(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)), RbTree::Node(parent, above, Color::Red, t, RbTree::Node(sibling, parent, Color::Black, sl, sr))));
        rewrite(plug(Context::Left(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), plug(up, RbTree::Node(parent, above, Color::Red, t, RbTree::Node(sibling, parent, Color::Black, sl, sr))));
        close();
    }

    ensures is_rb_root(plug(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)))) == 1 by {
        apply(ctx_rb_left_sibling(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_height(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_erase_case2_left_sibling(parent, sibling, black_height(t), sl, sr));
        apply(is_rb_black_node(parent, above, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)));
        apply(black_height_black_node(parent, above, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)));
        apply(rb_color_node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)));
        apply(ctx_rb_left_red_up(parent, above, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_black_focus(up, Nat::Succ(black_height(t)), Color::Red));
        have ctx_rb(up, black_height(RbTree::Node(parent, above, Color::Black(), t, RbTree::Node(sibling, parent, Color::Red(), sl, sr))), rb_color(RbTree::Node(parent, above, Color::Black(), t, RbTree::Node(sibling, parent, Color::Red(), sl, sr)))) == 1;
        apply(plug_rb_from_ctx_rb(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Left(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t, 0));
        apply(ctx_consistent_left_focus(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_left_sibling(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_left_up(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_parent(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr), above));
        apply(ctx_consistent_swap(up, parent, above, Color::Red, t, RbTree::Node(sibling, parent, Color::Black, sl, sr), RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)), 0));
        close();
    }
}

theorem ctx_erase_case2_right_red_exit(above: struct rb_node*, parent: struct rb_node*,
                                     sibling: struct rb_node*, t: RbTree, sl: RbTree,
                                     sr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Right(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), Nat::Succ(black_height(t)), Color::Black) == 1;
    requires rb_root_black(sl) == 1;
    requires rb_root_black(sr) == 1;
    requires rb_parent_consistent(plug(Context::Right(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)))
        == rb_inorder(plug(Context::Right(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t)) by {
        apply(plug_right_frame(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t));
        apply(rb_inorder_node_congruence(sibling, parent, Color::Red, Color::Black,
            sl, sl, sr, sr));
        apply(rb_inorder_node_congruence(parent, above, Color::Black, Color::Red, RbTree::Node(sibling, parent, Color::Red, sl, sr), RbTree::Node(sibling, parent, Color::Black, sl, sr), t, t));
        apply(plug_inorder_transport(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t), RbTree::Node(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), t)));
        rewrite(plug(Context::Right(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), plug(up, RbTree::Node(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), t)));
        close();
    }

    ensures is_rb_root(plug(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t))) == 1 by {
        apply(ctx_rb_right_sibling(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_right_height(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(nat_eq_symmetric(black_height(RbTree::Node(sibling, parent, Color::Black, sl, sr)), Nat::Succ(black_height(t))));
        apply(ctx_erase_case2_left_sibling(parent, sibling, black_height(t), sl, sr));
        apply(nat_eq_symmetric(black_height(t), black_height(RbTree::Node(sibling, parent, Color::Red, sl, sr))));
        apply(is_rb_black_node(parent, above, RbTree::Node(sibling, parent, Color::Red, sl, sr), t));
        apply(black_height_black_node(parent, above, RbTree::Node(sibling, parent, Color::Red, sl, sr), t));
        apply(rb_color_node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t));
        apply(ctx_rb_right_red_up(parent, above, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_black_focus(up, Nat::Succ(black_height(t)), Color::Red));
        have ctx_rb(up, black_height(RbTree::Node(parent, above, Color::Black(), RbTree::Node(sibling, parent, Color::Red(), sl, sr), t)), rb_color(RbTree::Node(parent, above, Color::Black(), RbTree::Node(sibling, parent, Color::Red(), sl, sr), t))) == 1;
        apply(plug_rb_from_ctx_rb(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Right(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t, 0));
        apply(ctx_consistent_right_focus(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_right_sibling(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_right_up(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_parent(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t, above));
        apply(ctx_consistent_swap(up, parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Black, sl, sr), t, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t), 0));
        close();
    }
}

theorem ctx_erase_case2_left_black_step(above: struct rb_node*, parent: struct rb_node*,
                                       sibling: struct rb_node*, t: RbTree, sl: RbTree,
                                       sr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), Nat::Succ(black_height(t)), Color::Black) == 1;
    requires rb_root_black(sl) == 1;
    requires rb_root_black(sr) == 1;
    requires rb_parent_consistent(plug(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))))
        == rb_inorder(plug(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t)) by {
        apply(plug_left_frame(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t));
        apply(rb_inorder_node_congruence(sibling, parent, Color::Red, Color::Black,
            sl, sl, sr, sr));
        apply(rb_inorder_node_congruence(parent, above, Color::Black, Color::Black, t, t, RbTree::Node(sibling, parent, Color::Red, sl, sr), RbTree::Node(sibling, parent, Color::Black, sl, sr)));
        apply(plug_inorder_transport(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)), RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Black, sl, sr))));
        rewrite(plug(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), plug(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Black, sl, sr))));
        close();
    }

    ensures is_rb(RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))) == 1 by {
        apply(ctx_rb_left_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_height(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_erase_case2_left_sibling(parent, sibling, black_height(t), sl, sr));
        apply(is_rb_black_node(parent, above, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)));
        close();
    }

    ensures rb_root_black(RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))) == 1 by {
        apply(rb_root_black_black_node(parent, above, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)));
        close();
    }

    ensures ctx_rb(up, Nat::Succ(black_height(RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)))), Color::Black) == 1 by {
        apply(ctx_rb_left_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_height(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_erase_case2_left_sibling(parent, sibling, black_height(t), sl, sr));
        apply(black_height_black_node(parent, above, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)));
        apply(ctx_rb_left_black_up(parent, above, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        rewrite(black_height(RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))), Nat::Succ(black_height(t)));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t, 0));
        apply(ctx_consistent_left_focus(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_left_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_left_up(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_parent(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr), above));
        apply(ctx_consistent_swap(up, parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Black, sl, sr), RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)), 0));
        close();
    }
}

theorem ctx_erase_case2_right_black_step(above: struct rb_node*, parent: struct rb_node*,
                                       sibling: struct rb_node*, t: RbTree, sl: RbTree,
                                       sr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), Nat::Succ(black_height(t)), Color::Black) == 1;
    requires rb_root_black(sl) == 1;
    requires rb_root_black(sr) == 1;
    requires rb_parent_consistent(plug(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)))
        == rb_inorder(plug(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t)) by {
        apply(plug_right_frame(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t));
        apply(rb_inorder_node_congruence(sibling, parent, Color::Red, Color::Black,
            sl, sl, sr, sr));
        apply(rb_inorder_node_congruence(parent, above, Color::Black, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), RbTree::Node(sibling, parent, Color::Black, sl, sr), t, t));
        apply(plug_inorder_transport(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t), RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), t)));
        rewrite(plug(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t), plug(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), t)));
        close();
    }

    ensures is_rb(RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)) == 1 by {
        apply(ctx_rb_right_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_right_height(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(nat_eq_symmetric(black_height(RbTree::Node(sibling, parent, Color::Black, sl, sr)), Nat::Succ(black_height(t))));
        apply(ctx_erase_case2_left_sibling(parent, sibling, black_height(t), sl, sr));
        apply(nat_eq_symmetric(black_height(t), black_height(RbTree::Node(sibling, parent, Color::Red, sl, sr))));
        apply(is_rb_black_node(parent, above, RbTree::Node(sibling, parent, Color::Red, sl, sr), t));
        close();
    }

    ensures rb_root_black(RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)) == 1 by {
        apply(rb_root_black_black_node(parent, above, RbTree::Node(sibling, parent, Color::Red, sl, sr), t));
        close();
    }

    ensures ctx_rb(up, Nat::Succ(black_height(RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t))), Color::Black) == 1 by {
        apply(ctx_rb_right_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_right_height(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(nat_eq_symmetric(black_height(RbTree::Node(sibling, parent, Color::Black, sl, sr)), Nat::Succ(black_height(t))));
        apply(ctx_erase_case2_left_sibling(parent, sibling, black_height(t), sl, sr));
        apply(black_height_black_node(parent, above, RbTree::Node(sibling, parent, Color::Red, sl, sr), t));
        apply(ctx_rb_right_black_up(parent, above, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        rewrite(black_height(RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)), Nat::Succ(black_height(t)));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up), t, 0));
        apply(ctx_consistent_right_focus(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_right_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(ctx_consistent_right_up(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node_parent(sibling, parent, Color::Black, sl, sr, parent));
        apply(rb_parent_consistent_node(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t, above));
        apply(ctx_consistent_swap(up, parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Black, sl, sr), t, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t), 0));
        close();
    }
}

theorem ctx_erase_root_exit(t: RbTree) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;

    ensures is_rb_root(plug(Context::Top, t)) == 1 by {
        apply(is_rb_root_from_parts(t));
        reveal(plug(Context::Top, t));
        rewrite(plug(Context::Top, t), t);
        close();
    }
}

theorem ctx_erase_case1_left_parent_black(above: struct rb_node*, parent: struct rb_node*,
                                         pcolor: Color, sibling: struct rb_node*, sl: RbTree,
                                         sr: RbTree, up: Context, bh: Nat) {
    requires ctx_rb(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), bh, Color::Black) == 1;

    ensures pcolor == Color::Black by {
        let ih = induct(pcolor);
        match pcolor {
            Color::Red => {
                apply(ctx_rb_left_colors(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, bh, Color::Black));
                apply(rb_color_node(sibling, parent, Color::Red, sl, sr));
                have node_color_ok(Color::Red, Color::Black, Color::Red) != 1 by {
                    reveal(node_color_ok(Color::Red, Color::Black, Color::Red));
                    rewrite(node_color_ok(Color::Red, Color::Black, Color::Red), ((if color_black(Color::Black()) == 1 { (if color_black(Color::Red()) == 1 { 1 } else { 0 }) } else { 0 }) as int32));
                    reveal(color_black(Color::Black));
                    rewrite(color_black(Color::Black), (1 as int32));
                    reveal(color_black(Color::Red));
                    rewrite(color_black(Color::Red), (0 as int32));
                    close();
                }
                have node_color_ok(Color::Red, Color::Black, rb_color(RbTree::Node(sibling, parent, Color::Red, sl, sr))) != 1 by {
                    rewrite(rb_color(RbTree::Node(sibling, parent, Color::Red, sl, sr)), Color::Red);
                    close();
                }
                close();
            }
            Color::Black => {
                close();
            }
        }
    }
}

theorem ctx_erase_case1_left_step(above: struct rb_node*, parent: struct rb_node*,
                                 sibling: struct rb_node*, t: RbTree, sl: RbTree,
                                 sr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), Nat::Succ(black_height(t)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t), 0) == 1;

    ensures ctx_rb(Context::Left(parent, sibling, Color::Red, rb_reparent(sl, parent), Context::Left(sibling, above, Color::Black, sr, up)), Nat::Succ(black_height(t)), Color::Black) == 1 by {
        apply(ctx_rb_left_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_height(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_black_up(parent, above, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_node_left(sibling, parent, Color::Red, sl, sr));
        apply(is_rb_node_right(sibling, parent, Color::Red, sl, sr));
        apply(is_rb_node_black_heights(sibling, parent, Color::Red, sl, sr));
        apply(black_height_red_node(sibling, parent, sl, sr));
        apply(is_rb_red_node_children_are_black(sibling, parent, sl, sr));
        apply(is_rb_red_node_right_child_is_black(sibling, parent, sl, sr));
        apply(rb_reparent_preserves_is_rb(sl, parent));
        apply(rb_reparent_preserves_black_height(sl, parent));
        apply(rb_reparent_preserves_rb_root_black(sl, parent));
        apply(node_color_ok_black(Color::Red, rb_color(sr)));
        apply(frame_black_height_black(Nat::Succ(black_height(t))));
        have Nat::Succ(black_height(t)) == black_height(sr);
        have ctx_rb(up, frame_black_height(Color::Black(), Nat::Succ(black_height(t))), Color::Black()) == 1;
        apply(ctx_rb_left_frame(sibling, above, Color::Black, sr, up, Nat::Succ(black_height(t)), Color::Red));
        apply(color_black_of_rb_color(rb_reparent(sl, parent)));
        apply(color_black_black());
        have color_black(rb_color(rb_reparent(sl, parent))) == 1;
        apply(node_color_ok_red(Color::Black, rb_color(rb_reparent(sl, parent))));
        apply(frame_black_height_red(Nat::Succ(black_height(t))));
        have ctx_rb(Context::Left(sibling, above, Color::Black, sr, up),
            frame_black_height(Color::Red, Nat::Succ(black_height(t))), Color::Red) == 1 by {
            rewrite(frame_black_height(Color::Red, Nat::Succ(black_height(t))), Nat::Succ(black_height(t)));
            close();
        }
        have is_rb(rb_reparent(sl, parent)) == 1;
        have Nat::Succ(black_height(t)) == black_height(rb_reparent(sl, parent));
        apply(ctx_rb_left_frame(parent, sibling, Color::Red, rb_reparent(sl, parent),
            Context::Left(sibling, above, Color::Black, sr, up), Nat::Succ(black_height(t)), Color::Black));
        close();
    }

    ensures rb_root_black(rb_reparent(sl, parent)) == 1 by {
        apply(ctx_rb_left_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_red_node_children_are_black(sibling, parent, sl, sr));
        apply(rb_reparent_preserves_rb_root_black(sl, parent));
        rewrite(rb_root_black(rb_reparent(sl, parent)), rb_root_black(sl));
        close();
    }

    ensures rb_inorder(plug(Context::Left(parent, sibling, Color::Red, rb_reparent(sl, parent), Context::Left(sibling, above, Color::Black, sr, up)), t)) == rb_inorder(plug(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t)) by {
        apply(plug_left_in_left(above, sibling, parent, Color::Black, Color::Red, rb_reparent(sl, parent), sr, up, t));
        apply(plug_left_frame(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t));
        have rb_rotate_left(RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))) == RbTree::Node(sibling, above, Color::Red, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(sl, parent)), sr);
        apply(rb_rotate_left_node_preserves_inorder(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr)));
        apply(rb_inorder_node_congruence(parent, sibling, Color::Red, Color::Black, t, t, rb_reparent(sl, parent), rb_reparent(sl, parent)));
        apply(rb_inorder_node_congruence(sibling, above, Color::Black, Color::Red, RbTree::Node(parent, sibling, Color::Red, t, rb_reparent(sl, parent)), RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(sl, parent)), sr, sr));
        have rb_inorder(RbTree::Node(sibling, above, Color::Black(), RbTree::Node(parent, sibling, Color::Red(), t, rb_reparent(sl, parent)), sr)) == rb_inorder(RbTree::Node(parent, above, Color::Black(), t, RbTree::Node(sibling, parent, Color::Red(), sl, sr)));
        apply(plug_inorder_transport(up, RbTree::Node(sibling, above, Color::Black, RbTree::Node(parent, sibling, Color::Red, t, rb_reparent(sl, parent)), sr), RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))));
        rewrite(plug(Context::Left(parent, sibling, Color::Red, rb_reparent(sl, parent), Context::Left(sibling, above, Color::Black, sr, up)), t), plug(up, RbTree::Node(sibling, above, Color::Black, RbTree::Node(parent, sibling, Color::Red, t, rb_reparent(sl, parent)), sr)));
        rewrite(plug(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t), plug(up, RbTree::Node(parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr))));
        close();
    }

    ensures rb_parent_consistent(plug(Context::Left(parent, sibling, Color::Red, rb_reparent(sl, parent), Context::Left(sibling, above, Color::Black, sr, up)), t), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Left(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t, 0));
        apply(ctx_consistent_left_focus(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t, 0));
        apply(ctx_consistent_left_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t, 0));
        apply(ctx_consistent_left_up(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_reparent_parent_consistent(sl, sibling, parent));
        apply(rb_node_is_reflexive(sibling));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, sibling, Color::Red, t, rb_reparent(sl, parent), sibling));
        apply(rb_parent_consistent_node(sibling, above, Color::Black, RbTree::Node(parent, sibling, Color::Red, t, rb_reparent(sl, parent)), sr, above));
        apply(ctx_consistent_swap(up, parent, above, Color::Black, t, RbTree::Node(sibling, parent, Color::Red, sl, sr), RbTree::Node(sibling, above, Color::Black, RbTree::Node(parent, sibling, Color::Red, t, rb_reparent(sl, parent)), sr), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(sibling, above, Color::Black, RbTree::Node(parent, sibling, Color::Red, t, rb_reparent(sl, parent)), sr), 0));
        apply(plug_left_in_left(above, sibling, parent, Color::Black, Color::Red, rb_reparent(sl, parent), sr, up, t));
        rewrite(plug(Context::Left(parent, sibling, Color::Red, rb_reparent(sl, parent), Context::Left(sibling, above, Color::Black, sr, up)), t), plug(up, RbTree::Node(sibling, above, Color::Black, RbTree::Node(parent, sibling, Color::Red, t, rb_reparent(sl, parent)), sr)));
        close();
    }
}

theorem ctx_erase_case1_right_parent_black(above: struct rb_node*, parent: struct rb_node*,
                                         pcolor: Color, sibling: struct rb_node*, sl: RbTree,
                                         sr: RbTree, up: Context, bh: Nat) {
    requires ctx_rb(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), bh, Color::Black) == 1;

    ensures pcolor == Color::Black by {
        let ih = induct(pcolor);
        match pcolor {
            Color::Red => {
                apply(ctx_rb_right_colors(parent, above, Color::Red, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, bh, Color::Black));
                apply(rb_color_node(sibling, parent, Color::Red, sl, sr));
                have node_color_ok(Color::Red, Color::Red, Color::Black) != 1 by {
                    reveal(node_color_ok(Color::Red, Color::Red, Color::Black));
                    rewrite(node_color_ok(Color::Red, Color::Red, Color::Black), ((if color_black(Color::Red()) == 1 { (if color_black(Color::Black()) == 1 { 1 } else { 0 }) } else { 0 }) as int32));
                    reveal(color_black(Color::Black));
                    rewrite(color_black(Color::Black), (1 as int32));
                    reveal(color_black(Color::Red));
                    rewrite(color_black(Color::Red), (0 as int32));
                    close();
                }
                have node_color_ok(Color::Red, rb_color(RbTree::Node(sibling, parent, Color::Red, sl, sr)), Color::Black) != 1 by {
                    rewrite(rb_color(RbTree::Node(sibling, parent, Color::Red, sl, sr)), Color::Red);
                    close();
                }
                close();
            }
            Color::Black => {
                close();
            }
        }
    }
}

theorem ctx_erase_case1_right_step(above: struct rb_node*, parent: struct rb_node*,
                                 sibling: struct rb_node*, t: RbTree, sl: RbTree,
                                 sr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), Nat::Succ(black_height(t)), Color::Black) == 1;
    requires rb_parent_consistent(plug(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t), 0) == 1;

    ensures ctx_rb(Context::Right(parent, sibling, Color::Red, rb_reparent(sr, parent), Context::Right(sibling, above, Color::Black, sl, up)), Nat::Succ(black_height(t)), Color::Black) == 1 by {
        apply(ctx_rb_right_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_right_height(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(nat_eq_symmetric(black_height(RbTree::Node(sibling, parent, Color::Red, sl, sr)), Nat::Succ(black_height(t))));
        apply(ctx_rb_right_black_up(parent, above, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_node_left(sibling, parent, Color::Red, sl, sr));
        apply(is_rb_node_right(sibling, parent, Color::Red, sl, sr));
        apply(is_rb_node_black_heights(sibling, parent, Color::Red, sl, sr));
        apply(black_height_red_node(sibling, parent, sl, sr));
        apply(is_rb_red_node_right_child_is_black(sibling, parent, sl, sr));
        apply(is_rb_red_node_children_are_black(sibling, parent, sl, sr));
        apply(rb_reparent_preserves_is_rb(sr, parent));
        apply(rb_reparent_preserves_black_height(sr, parent));
        apply(rb_reparent_preserves_rb_root_black(sr, parent));
        apply(node_color_ok_black(rb_color(sl), Color::Red));
        apply(frame_black_height_black(Nat::Succ(black_height(t))));
        have Nat::Succ(black_height(t)) == black_height(sl);
        apply(nat_eq_symmetric(Nat::Succ(black_height(t)), black_height(sl)));
        have ctx_rb(up, frame_black_height(Color::Black(), Nat::Succ(black_height(t))), Color::Black()) == 1;
        apply(ctx_rb_right_frame(sibling, above, Color::Black, sl, up, Nat::Succ(black_height(t)), Color::Red));
        apply(color_black_of_rb_color(rb_reparent(sr, parent)));
        apply(color_black_black());
        have color_black(rb_color(rb_reparent(sr, parent))) == 1;
        apply(node_color_ok_red(rb_color(rb_reparent(sr, parent)), Color::Black));
        apply(frame_black_height_red(Nat::Succ(black_height(t))));
        have ctx_rb(Context::Right(sibling, above, Color::Black, sl, up),
            frame_black_height(Color::Red, Nat::Succ(black_height(t))), Color::Red) == 1 by {
            rewrite(frame_black_height(Color::Red, Nat::Succ(black_height(t))), Nat::Succ(black_height(t)));
            close();
        }
        have is_rb(rb_reparent(sr, parent)) == 1;
        have black_height(rb_reparent(sr, parent)) == Nat::Succ(black_height(t));
        apply(ctx_rb_right_frame(parent, sibling, Color::Red, rb_reparent(sr, parent),
            Context::Right(sibling, above, Color::Black, sl, up), Nat::Succ(black_height(t)), Color::Black));
        close();
    }

    ensures rb_root_black(rb_reparent(sr, parent)) == 1 by {
        apply(ctx_rb_right_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_red_node_right_child_is_black(sibling, parent, sl, sr));
        apply(rb_reparent_preserves_rb_root_black(sr, parent));
        rewrite(rb_root_black(rb_reparent(sr, parent)), rb_root_black(sr));
        close();
    }

    ensures rb_inorder(plug(Context::Right(parent, sibling, Color::Red, rb_reparent(sr, parent), Context::Right(sibling, above, Color::Black, sl, up)), t)) == rb_inorder(plug(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t)) by {
        apply(plug_right_in_right(above, sibling, parent, Color::Black, Color::Red, rb_reparent(sr, parent), sl, up, t));
        apply(plug_right_frame(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t));
        have rb_rotate_right(RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)) == RbTree::Node(sibling, above, Color::Red, sl, RbTree::Node(parent, sibling, Color::Black, rb_reparent(sr, parent), t));
        apply(rb_rotate_right_node_preserves_inorder(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t));
        apply(rb_inorder_node_congruence(parent, sibling, Color::Red, Color::Black, rb_reparent(sr, parent), rb_reparent(sr, parent), t, t));
        apply(rb_inorder_node_congruence(sibling, above, Color::Black, Color::Red, sl, sl, RbTree::Node(parent, sibling, Color::Red, rb_reparent(sr, parent), t), RbTree::Node(parent, sibling, Color::Black, rb_reparent(sr, parent), t)));
        have rb_inorder(RbTree::Node(sibling, above, Color::Black(), sl, RbTree::Node(parent, sibling, Color::Red(), rb_reparent(sr, parent), t))) == rb_inorder(RbTree::Node(parent, above, Color::Black(), RbTree::Node(sibling, parent, Color::Red(), sl, sr), t));
        apply(plug_inorder_transport(up, RbTree::Node(sibling, above, Color::Black, sl, RbTree::Node(parent, sibling, Color::Red, rb_reparent(sr, parent), t)), RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)));
        rewrite(plug(Context::Right(parent, sibling, Color::Red, rb_reparent(sr, parent), Context::Right(sibling, above, Color::Black, sl, up)), t), plug(up, RbTree::Node(sibling, above, Color::Black, sl, RbTree::Node(parent, sibling, Color::Red, rb_reparent(sr, parent), t))));
        rewrite(plug(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t), plug(up, RbTree::Node(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t)));
        close();
    }

    ensures rb_parent_consistent(plug(Context::Right(parent, sibling, Color::Red, rb_reparent(sr, parent), Context::Right(sibling, above, Color::Black, sl, up)), t), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Right(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up), t, 0));
        apply(ctx_consistent_right_focus(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t, 0));
        apply(ctx_consistent_right_sibling(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t, 0));
        apply(ctx_consistent_right_up(parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Red, sl, sr, parent));
        apply(rb_reparent_parent_consistent(sr, sibling, parent));
        apply(rb_node_is_reflexive(sibling));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, sibling, Color::Red, rb_reparent(sr, parent), t, sibling));
        apply(rb_parent_consistent_node(sibling, above, Color::Black, sl, RbTree::Node(parent, sibling, Color::Red, rb_reparent(sr, parent), t), above));
        apply(ctx_consistent_swap(up, parent, above, Color::Black, RbTree::Node(sibling, parent, Color::Red, sl, sr), t, RbTree::Node(sibling, above, Color::Black, sl, RbTree::Node(parent, sibling, Color::Red, rb_reparent(sr, parent), t)), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(sibling, above, Color::Black, sl, RbTree::Node(parent, sibling, Color::Red, rb_reparent(sr, parent), t)), 0));
        apply(plug_right_in_right(above, sibling, parent, Color::Black, Color::Red, rb_reparent(sr, parent), sl, up, t));
        rewrite(plug(Context::Right(parent, sibling, Color::Red, rb_reparent(sr, parent), Context::Right(sibling, above, Color::Black, sl, up)), t), plug(up, RbTree::Node(sibling, above, Color::Black, sl, RbTree::Node(parent, sibling, Color::Red, rb_reparent(sr, parent), t))));
        close();
    }
}

theorem node_color_ok_black_children(color: Color) {
    ensures node_color_ok(color, Color::Black, Color::Black) == 1 by {
        let ih = induct(color);
        match color {
            Color::Red => {
                apply(color_black_black());
                apply(node_color_ok_red(Color::Black, Color::Black));
                close();
            }
            Color::Black => {
                apply(node_color_ok_black(Color::Black, Color::Black));
                close();
            }
        }
    }
}

theorem ctx_erase_case4_left_exit(above: struct rb_node*, parent: struct rb_node*, pcolor: Color,
                                 sibling: struct rb_node*, red: struct rb_node*, t: RbTree,
                                 near: RbTree, rl: RbTree, rr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), Nat::Succ(black_height(t)), Color::Black) == 1;

    requires rb_parent_consistent(plug(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)))) == rb_inorder(plug(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t)) by {
        apply(plug_left_frame(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t));
        have rb_rotate_left(RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)))) == RbTree::Node(sibling, above, Color::Black, RbTree::Node(parent, sibling, pcolor, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Red, rl, rr));
        apply(rb_rotate_left_node_preserves_inorder(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr))));
        apply(rb_inorder_node_congruence(parent, sibling, Color::Black, pcolor, t, t, rb_reparent(near, parent), rb_reparent(near, parent)));
        apply(rb_inorder_node_congruence(red, sibling, Color::Black, Color::Red, rl, rl, rr, rr));
        apply(rb_inorder_node_congruence(sibling, above, pcolor, Color::Black,
            RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(parent, sibling, pcolor, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(red, sibling, Color::Red, rl, rr)));
        have rb_inorder(RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black(), t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black(), rl, rr))) == rb_inorder(RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black(), near, RbTree::Node(red, sibling, Color::Red(), rl, rr))));
        apply(plug_inorder_transport(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)), RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)))));
        rewrite(plug(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t), plug(up, RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)))));
        close();
    }

    ensures is_rb_root(plug(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)))) == 1 by {
        apply(ctx_rb_left_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_height(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_node_left(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(is_rb_node_right(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(is_rb_node_black_heights(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(black_height_black_node(sibling, parent, near, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(is_rb_node_left(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_right(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_black_heights(red, sibling, Color::Red, rl, rr));
        apply(black_height_red_node(red, sibling, rl, rr));
        have black_height(t) == black_height(near) by close();
        apply(rb_reparent_preserves_is_rb(near, parent));
        apply(rb_reparent_preserves_black_height(near, parent));
        have is_rb(rb_reparent(near, parent)) == 1;
        have black_height(t) == black_height(rb_reparent(near, parent));
        apply(is_rb_black_node(parent, sibling, t, rb_reparent(near, parent)));
        apply(is_rb_black_node(red, sibling, rl, rr));
        apply(black_height_black_node(parent, sibling, t, rb_reparent(near, parent)));
        apply(black_height_black_node(red, sibling, rl, rr));
        apply(rb_color_node(parent, sibling, Color::Black, t, rb_reparent(near, parent)));
        apply(rb_color_node(red, sibling, Color::Black, rl, rr));
        apply(node_color_ok_black_children(pcolor));
        have black_height(RbTree::Node(parent, sibling, Color::Black(), t, rb_reparent(near, parent))) == black_height(RbTree::Node(red, sibling, Color::Black(), rl, rr));
        have node_color_ok(pcolor, rb_color(RbTree::Node(parent, sibling, Color::Black(), t, rb_reparent(near, parent))), rb_color(RbTree::Node(red, sibling, Color::Black(), rl, rr))) == 1;
        apply(is_rb_node_from_parts(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)));
        apply(black_height_node_frame(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)));
        apply(rb_color_node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)));
        have ctx_rb(up, black_height(RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black(), t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black(), rl, rr))), rb_color(RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black(), t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black(), rl, rr)))) == 1;
        apply(plug_rb_from_ctx_rb(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr))));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr))), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t, 0));
        apply(ctx_consistent_left_focus(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t, 0));
        apply(ctx_consistent_left_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t, 0));
        apply(ctx_consistent_left_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr), parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr), parent));
        apply(rb_parent_consistent_node_left(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_parent_consistent_node_right(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_reparent_parent_consistent(near, sibling, parent));
        apply(rb_node_is_reflexive(sibling));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, sibling, Color::Black, t, rb_reparent(near, parent), sibling));
        apply(rb_parent_consistent_node(red, sibling, Color::Black, rl, rr, sibling));
        apply(rb_parent_consistent_node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr), above));
        apply(ctx_consistent_swap(up, parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, near, RbTree::Node(red, sibling, Color::Red, rl, rr)), RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(parent, sibling, Color::Black, t, rb_reparent(near, parent)), RbTree::Node(red, sibling, Color::Black, rl, rr)), 0));
        close();
    }
}

theorem ctx_erase_case4_right_exit(above: struct rb_node*, parent: struct rb_node*, pcolor: Color,
                                 sibling: struct rb_node*, red: struct rb_node*, t: RbTree,
                                 near: RbTree, rl: RbTree, rr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up), Nat::Succ(black_height(t)), Color::Black) == 1;

    requires rb_parent_consistent(plug(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)))) == rb_inorder(plug(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up), t)) by {
        apply(plug_right_frame(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up, t));
        have rb_rotate_right(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), t)) == RbTree::Node(sibling, above, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), RbTree::Node(parent, sibling, pcolor, rb_reparent(near, parent), t)) by {
            reveal(rb_rotate_right(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), t)));
            rewrite(rb_rotate_right(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), t)), RbTree::Node(sibling, above, Color::Black(), RbTree::Node(red, sibling, Color::Red(), rl, rr), RbTree::Node(parent, sibling, pcolor, rb_reparent(near, parent), t)));
            close();
        }
        apply(rb_rotate_right_node_preserves_inorder(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), t));
        apply(rb_inorder_node_congruence(parent, sibling, Color::Black, pcolor, rb_reparent(near, parent), rb_reparent(near, parent), t, t));
        apply(rb_inorder_node_congruence(red, sibling, Color::Black, Color::Red, rl, rl, rr, rr));
        apply(rb_inorder_node_congruence(sibling, above, pcolor, Color::Black,
            RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(red, sibling, Color::Red, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t), RbTree::Node(parent, sibling, pcolor, rb_reparent(near, parent), t)));
        have rb_inorder(RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black(), rl, rr), RbTree::Node(parent, sibling, Color::Black(), rb_reparent(near, parent), t))) == rb_inorder(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black(), RbTree::Node(red, sibling, Color::Red(), rl, rr), near), t));
        apply(plug_inorder_transport(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)), RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), t)));
        rewrite(plug(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up), t), plug(up, RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), t)));
        close();
    }

    ensures is_rb_root(plug(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)))) == 1 by {
        apply(ctx_rb_right_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_right_height(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up, Nat::Succ(black_height(t)), Color::Black));
        apply(nat_eq_symmetric(black_height(RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near)), Nat::Succ(black_height(t))));
        apply(ctx_rb_right_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_node_left(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near));
        apply(is_rb_node_right(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near));
        apply(is_rb_node_black_heights(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near));
        apply(black_height_black_node(sibling, parent, RbTree::Node(red, sibling, Color::Red, rl, rr), near));
        apply(is_rb_node_left(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_right(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_black_heights(red, sibling, Color::Red, rl, rr));
        apply(black_height_red_node(red, sibling, rl, rr));
        have black_height(t) == black_height(near) by close();
        apply(rb_reparent_preserves_is_rb(near, parent));
        apply(rb_reparent_preserves_black_height(near, parent));
        have black_height(t) == black_height(rb_reparent(near, parent));
        apply(nat_eq_symmetric(black_height(t), black_height(rb_reparent(near, parent))));
        have is_rb(rb_reparent(near, parent)) == 1;
        apply(is_rb_black_node(parent, sibling, rb_reparent(near, parent), t));
        apply(is_rb_black_node(red, sibling, rl, rr));
        apply(black_height_black_node(parent, sibling, rb_reparent(near, parent), t));
        apply(black_height_black_node(red, sibling, rl, rr));
        apply(rb_color_node(parent, sibling, Color::Black, rb_reparent(near, parent), t));
        apply(rb_color_node(red, sibling, Color::Black, rl, rr));
        apply(node_color_ok_black_children(pcolor));
        have black_height(RbTree::Node(parent, sibling, Color::Black(), rb_reparent(near, parent), t)) == black_height(RbTree::Node(red, sibling, Color::Black(), rl, rr));
        apply(nat_eq_symmetric(black_height(RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)), black_height(RbTree::Node(red, sibling, Color::Black, rl, rr))));
        have node_color_ok(pcolor, rb_color(RbTree::Node(red, sibling, Color::Black(), rl, rr)), rb_color(RbTree::Node(parent, sibling, Color::Black(), rb_reparent(near, parent), t))) == 1;
        apply(is_rb_node_from_parts(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)));
        apply(black_height_node_frame(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)));
        apply(rb_color_node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)));
        have black_height(RbTree::Node(red, sibling, Color::Black, rl, rr)) == Nat::Succ(black_height(t));
        have ctx_rb(up, black_height(RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black(), rl, rr), RbTree::Node(parent, sibling, Color::Black(), rb_reparent(near, parent), t))), rb_color(RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black(), rl, rr), RbTree::Node(parent, sibling, Color::Black(), rb_reparent(near, parent), t)))) == 1;
        apply(plug_rb_from_ctx_rb(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t))));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t))), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up), t, 0));
        apply(ctx_consistent_right_focus(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up, t, 0));
        apply(ctx_consistent_right_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up, t, 0));
        apply(ctx_consistent_right_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), up, t, 0));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near, parent));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near, parent));
        apply(rb_parent_consistent_node_left(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_parent_consistent_node_right(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_reparent_parent_consistent(near, sibling, parent));
        apply(rb_node_is_reflexive(sibling));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, sibling, Color::Black, rb_reparent(near, parent), t, sibling));
        apply(rb_parent_consistent_node(red, sibling, Color::Black, rl, rr, sibling));
        apply(rb_parent_consistent_node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t), above));
        apply(ctx_consistent_swap(up, parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), near), t, RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(sibling, above, pcolor, RbTree::Node(red, sibling, Color::Black, rl, rr), RbTree::Node(parent, sibling, Color::Black, rb_reparent(near, parent), t)), 0));
        close();
    }
}

theorem ctx_erase_case3_left_exit(above: struct rb_node*, parent: struct rb_node*, pcolor: Color,
                                  sibling: struct rb_node*, red: struct rb_node*, t: RbTree,
                                  far: RbTree, rl: RbTree, rr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up), Nat::Succ(black_height(t)), Color::Black) == 1;

    requires rb_parent_consistent(plug(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)))) == rb_inorder(plug(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up), t)) by {
        apply(plug_left_frame(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up, t));
        have rb_rotate_right_at_right(RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far))) == RbTree::Node(parent, above, pcolor, t, RbTree::Node(red, parent, Color::Red, rl, RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far))) by {
            reveal(rb_rotate_right_at_right(RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far))));
            rewrite(rb_rotate_right_at_right(RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far))), RbTree::Node(parent, above, pcolor, t, rb_rotate_right(RbTree::Node(sibling, parent, Color::Black(), RbTree::Node(red, sibling, Color::Red(), rl, rr), far))));
            reveal(rb_rotate_right(RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far)));
            rewrite(rb_rotate_right(RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far)), RbTree::Node(red, parent, Color::Red(), rl, RbTree::Node(sibling, red, Color::Black(), rb_reparent(rr, sibling), far)));
            close();
        }
        have rb_rotate_left(RbTree::Node(parent, above, pcolor, t, RbTree::Node(red, parent, Color::Red, rl, RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)))) == RbTree::Node(red, above, Color::Red, RbTree::Node(parent, red, pcolor, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far));
        apply(rb_rotate_right_at_right_preserves_inorder(RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far))));
        apply(rb_rotate_left_preserves_inorder(RbTree::Node(parent, above, pcolor, t, RbTree::Node(red, parent, Color::Red, rl, RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)))));
        apply(rb_inorder_node_congruence(parent, red, Color::Black, pcolor, t, t, rb_reparent(rl, parent), rb_reparent(rl, parent)));
        apply(rb_inorder_node_congruence(red, above, pcolor, Color::Red,
            RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(parent, red, pcolor, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)));
        have rb_inorder(RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black(), t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black(), rb_reparent(rr, sibling), far))) == rb_inorder(RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black(), RbTree::Node(red, sibling, Color::Red(), rl, rr), far)));
        apply(plug_inorder_transport(up, RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)), RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far))));
        rewrite(plug(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up), t), plug(up, RbTree::Node(parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far))));
        close();
    }

    ensures is_rb_root(plug(up, RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)))) == 1 by {
        apply(ctx_rb_left_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_height(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_left_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_node_left(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far));
        apply(is_rb_node_right(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far));
        apply(is_rb_node_black_heights(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far));
        apply(black_height_black_node(sibling, parent, RbTree::Node(red, sibling, Color::Red, rl, rr), far));
        apply(is_rb_node_left(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_right(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_black_heights(red, sibling, Color::Red, rl, rr));
        apply(is_rb_red_node_children_are_black(red, sibling, rl, rr));
        apply(is_rb_red_node_right_child_is_black(red, sibling, rl, rr));
        apply(black_height_red_node(red, sibling, rl, rr));
        have black_height(t) == black_height(RbTree::Node(red, sibling, Color::Red, rl, rr)) by close();
        apply(rb_reparent_preserves_is_rb(rl, parent));
        apply(rb_reparent_preserves_black_height(rl, parent));
        apply(rb_reparent_preserves_is_rb(rr, sibling));
        apply(rb_reparent_preserves_black_height(rr, sibling));
        have is_rb(rb_reparent(rl, parent)) == 1;
        have black_height(t) == black_height(rb_reparent(rl, parent));
        apply(is_rb_black_node(parent, red, t, rb_reparent(rl, parent)));
        have is_rb(rb_reparent(rr, sibling)) == 1;
        have black_height(rb_reparent(rr, sibling)) == black_height(far);
        apply(is_rb_black_node(sibling, red, rb_reparent(rr, sibling), far));
        apply(black_height_black_node(parent, red, t, rb_reparent(rl, parent)));
        apply(black_height_black_node(sibling, red, rb_reparent(rr, sibling), far));
        apply(rb_color_node(parent, red, Color::Black, t, rb_reparent(rl, parent)));
        apply(rb_color_node(sibling, red, Color::Black, rb_reparent(rr, sibling), far));
        apply(node_color_ok_black_children(pcolor));
        have black_height(RbTree::Node(parent, red, Color::Black(), t, rb_reparent(rl, parent))) == black_height(RbTree::Node(sibling, red, Color::Black(), rb_reparent(rr, sibling), far));
        have node_color_ok(pcolor, rb_color(RbTree::Node(parent, red, Color::Black(), t, rb_reparent(rl, parent))), rb_color(RbTree::Node(sibling, red, Color::Black(), rb_reparent(rr, sibling), far))) == 1;
        apply(is_rb_node_from_parts(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)));
        apply(black_height_node_frame(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)));
        apply(rb_color_node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)));
        have ctx_rb(up, black_height(RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black(), t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black(), rb_reparent(rr, sibling), far))), rb_color(RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black(), t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black(), rb_reparent(rr, sibling), far)))) == 1;
        apply(plug_rb_from_ctx_rb(up, RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far))));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far))), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Left(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up), t, 0));
        apply(ctx_consistent_left_focus(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up, t, 0));
        apply(ctx_consistent_left_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up, t, 0));
        apply(ctx_consistent_left_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far, parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far, parent));
        apply(rb_parent_consistent_node_left(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_parent_consistent_node_right(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_reparent_parent_consistent(rl, red, parent));
        apply(rb_reparent_parent_consistent(rr, red, sibling));
        apply(rb_node_is_reflexive(red));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, red, Color::Black, t, rb_reparent(rl, parent), red));
        apply(rb_parent_consistent_node(sibling, red, Color::Black, rb_reparent(rr, sibling), far, red));
        apply(rb_parent_consistent_node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far), above));
        apply(ctx_consistent_swap(up, parent, above, pcolor, t, RbTree::Node(sibling, parent, Color::Black, RbTree::Node(red, sibling, Color::Red, rl, rr), far), RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(red, above, pcolor, RbTree::Node(parent, red, Color::Black, t, rb_reparent(rl, parent)), RbTree::Node(sibling, red, Color::Black, rb_reparent(rr, sibling), far)), 0));
        close();
    }
}

theorem ctx_erase_case3_right_exit(above: struct rb_node*, parent: struct rb_node*, pcolor: Color,
                                  sibling: struct rb_node*, red: struct rb_node*, t: RbTree,
                                  far: RbTree, rl: RbTree, rr: RbTree, up: Context) {
    requires is_rb(t) == 1;
    requires rb_root_black(t) == 1;
    requires ctx_rb(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), Nat::Succ(black_height(t)), Color::Black) == 1;

    requires rb_parent_consistent(plug(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t), 0) == 1;

    ensures rb_inorder(plug(up, RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)))) == rb_inorder(plug(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t)) by {
        apply(plug_right_frame(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t));
        have rb_rotate_left_at_left(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), t)) == RbTree::Node(parent, above, pcolor, RbTree::Node(red, parent, Color::Red, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), rr), t) by {
            reveal(rb_rotate_left_at_left(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), t)));
            rewrite(rb_rotate_left_at_left(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), t)), RbTree::Node(parent, above, pcolor, rb_rotate_left(RbTree::Node(sibling, parent, Color::Black(), far, RbTree::Node(red, sibling, Color::Red(), rl, rr))), t));
            reveal(rb_rotate_left(RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr))));
            rewrite(rb_rotate_left(RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr))), RbTree::Node(red, parent, Color::Red(), RbTree::Node(sibling, red, Color::Black(), far, rb_reparent(rl, sibling)), rr));
            close();
        }
        have rb_rotate_right(RbTree::Node(parent, above, pcolor, RbTree::Node(red, parent, Color::Red, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), rr), t)) == RbTree::Node(red, above, Color::Red, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, pcolor, rb_reparent(rr, parent), t));
        apply(rb_rotate_left_at_left_preserves_inorder(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), t)));
        apply(rb_rotate_right_preserves_inorder(RbTree::Node(parent, above, pcolor, RbTree::Node(red, parent, Color::Red, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), rr), t)));
        apply(rb_inorder_node_congruence(parent, red, Color::Black, pcolor, rb_reparent(rr, parent), rb_reparent(rr, parent), t, t));
        apply(rb_inorder_node_congruence(red, above, pcolor, Color::Red,
            RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t), RbTree::Node(parent, red, pcolor, rb_reparent(rr, parent), t)));
        have rb_inorder(RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black(), far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black(), rb_reparent(rr, parent), t))) == rb_inorder(RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black(), far, RbTree::Node(red, sibling, Color::Red(), rl, rr)), t));
        apply(plug_inorder_transport(up, RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)), RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), t)));
        rewrite(plug(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t), plug(up, RbTree::Node(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), t)));
        close();
    }

    ensures is_rb_root(plug(up, RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)))) == 1 by {
        apply(ctx_rb_right_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, Nat::Succ(black_height(t)), Color::Black));
        apply(ctx_rb_right_height(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, Nat::Succ(black_height(t)), Color::Black));
        apply(nat_eq_symmetric(black_height(RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr))), Nat::Succ(black_height(t))));
        apply(ctx_rb_right_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, Nat::Succ(black_height(t)), Color::Black));
        apply(is_rb_node_left(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(is_rb_node_right(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(is_rb_node_black_heights(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(black_height_black_node(sibling, parent, far, RbTree::Node(red, sibling, Color::Red, rl, rr)));
        apply(is_rb_node_left(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_right(red, sibling, Color::Red, rl, rr));
        apply(is_rb_node_black_heights(red, sibling, Color::Red, rl, rr));
        apply(is_rb_red_node_children_are_black(red, sibling, rl, rr));
        apply(is_rb_red_node_right_child_is_black(red, sibling, rl, rr));
        apply(black_height_red_node(red, sibling, rl, rr));
        have black_height(t) == black_height(far) by close();
        apply(rb_reparent_preserves_is_rb(rl, sibling));
        apply(rb_reparent_preserves_black_height(rl, sibling));
        apply(rb_reparent_preserves_is_rb(rr, parent));
        apply(rb_reparent_preserves_black_height(rr, parent));
        have is_rb(rb_reparent(rr, parent)) == 1;
        have black_height(rb_reparent(rr, parent)) == black_height(t);
        apply(is_rb_black_node(parent, red, rb_reparent(rr, parent), t));
        have is_rb(rb_reparent(rl, sibling)) == 1;
        have black_height(far) == black_height(rb_reparent(rl, sibling));
        apply(is_rb_black_node(sibling, red, far, rb_reparent(rl, sibling)));
        apply(black_height_black_node(parent, red, rb_reparent(rr, parent), t));
        apply(black_height_black_node(sibling, red, far, rb_reparent(rl, sibling)));
        apply(rb_color_node(parent, red, Color::Black, rb_reparent(rr, parent), t));
        apply(rb_color_node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)));
        apply(node_color_ok_black_children(pcolor));
        have black_height(RbTree::Node(sibling, red, Color::Black(), far, rb_reparent(rl, sibling))) == black_height(RbTree::Node(parent, red, Color::Black(), rb_reparent(rr, parent), t));
        have node_color_ok(pcolor, rb_color(RbTree::Node(sibling, red, Color::Black(), far, rb_reparent(rl, sibling))), rb_color(RbTree::Node(parent, red, Color::Black(), rb_reparent(rr, parent), t))) == 1;
        apply(is_rb_node_from_parts(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)));
        apply(black_height_node_frame(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)));
        apply(rb_color_node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)));
        have black_height(RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling))) == Nat::Succ(black_height(t));
        have ctx_rb(up, black_height(RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black(), far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black(), rb_reparent(rr, parent), t))), rb_color(RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black(), far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black(), rb_reparent(rr, parent), t)))) == 1;
        apply(plug_rb_from_ctx_rb(up, RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t))));
        close();
    }

    ensures rb_parent_consistent(plug(up, RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t))), 0) == 1 by {
        apply(plug_parent_consistent_ctx(Context::Right(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up), t, 0));
        apply(ctx_consistent_right_focus(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t, 0));
        apply(ctx_consistent_right_sibling(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t, 0));
        apply(ctx_consistent_right_up(parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), up, t, 0));
        apply(rb_parent_consistent_node_left(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr), parent));
        apply(rb_parent_consistent_node_right(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr), parent));
        apply(rb_parent_consistent_node_left(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_parent_consistent_node_right(red, sibling, Color::Red, rl, rr, sibling));
        apply(rb_reparent_parent_consistent(rl, red, sibling));
        apply(rb_reparent_parent_consistent(rr, red, parent));
        apply(rb_node_is_reflexive(red));
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(parent, red, Color::Black, rb_reparent(rr, parent), t, red));
        apply(rb_parent_consistent_node(sibling, red, Color::Black, far, rb_reparent(rl, sibling), red));
        apply(rb_parent_consistent_node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t), above));
        apply(ctx_consistent_swap(up, parent, above, pcolor, RbTree::Node(sibling, parent, Color::Black, far, RbTree::Node(red, sibling, Color::Red, rl, rr)), t, RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)), 0));
        apply(plug_parent_consistent_transport(up, RbTree::Node(red, above, pcolor, RbTree::Node(sibling, red, Color::Black, far, rb_reparent(rl, sibling)), RbTree::Node(parent, red, Color::Black, rb_reparent(rr, parent), t)), 0));
        close();
    }
}

theorem ctx_erase_left_sibling_is_node(above: struct rb_node*, parent: struct rb_node*,
                                      pcolor: Color, sibling_model: RbTree, up: Context,
                                      bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Left(parent, above, pcolor, sibling_model, up), Nat::Succ(bh),
        focus_color) == 1;

    ensures sibling_model != RbTree::Empty by {
        let ih = induct(sibling_model);
        match sibling_model {
            RbTree::Empty => {
                apply(ctx_rb_left_height(parent, above, pcolor, RbTree::Empty, up, Nat::Succ(bh), focus_color));
                have black_height(RbTree::Empty) == Nat::Zero;
                have Nat::Succ(bh) == Nat::Zero;
                close();
            }
            RbTree::Node(node, node_parent, color, left, right) => {
                close();
            }
        }
    }
}

theorem ctx_erase_right_sibling_is_node(above: struct rb_node*, parent: struct rb_node*,
                                      pcolor: Color, sibling_model: RbTree, up: Context,
                                      bh: Nat, focus_color: Color) {
    requires ctx_rb(Context::Right(parent, above, pcolor, sibling_model, up), Nat::Succ(bh),
        focus_color) == 1;

    ensures sibling_model != RbTree::Empty by {
        let ih = induct(sibling_model);
        match sibling_model {
            RbTree::Empty => {
                apply(ctx_rb_right_height(parent, above, pcolor, RbTree::Empty, up, Nat::Succ(bh), focus_color));
                have black_height(RbTree::Empty) == Nat::Zero;
                have Nat::Zero == Nat::Succ(bh);
                close();
            }
            RbTree::Node(node, node_parent, color, left, right) => {
                close();
            }
        }
    }
}

// Pure context helpers are shared without importing C resource declarations.
function color_bit(color: Color) -> int {
    match color {
        Color::Red => 0,
        Color::Black => 1,
    }
}

function rb_color_bit(tree: RbTree) -> int {
    match tree {
        RbTree::Empty => 0,
        RbTree::Node(identity, parent, color, left, right) => color_bit(color),
    }
}

function rb_has_parent(tree: RbTree, p: struct rb_node*) -> int32 {
    match tree {
        RbTree::Empty => 0,
        RbTree::Node(identity, parent, color, left, right) =>
            if parent == p { 1 } else { 0 },
    }
}

function ctx_node_is(ctx: Context, p: struct rb_node*) -> int32 {
    match ctx {
        Context::Top => if p == 0 { 1 } else { 0 },
        Context::Left(identity, grandparent, color, sibling_model, up_model) =>
            if p == identity { 1 } else { 0 },
        Context::Right(identity, grandparent, color, sibling_model, up_model) =>
            if p == identity { 1 } else { 0 },
    }
}

function ctx_reroot(ctx: Context, p: struct rb_node*) -> Context {
    match ctx {
        Context::Top => Context::Top,
        Context::Left(identity, grandparent, color, sibling_model, up_model) =>
            Context::Left(p, grandparent, color, sibling_model, up_model),
        Context::Right(identity, grandparent, color, sibling_model, up_model) =>
            Context::Right(p, grandparent, color, sibling_model, up_model),
    }
}

function rb_tree_parent_consistent(t: RbTree) -> int32 {
    rb_parent_consistent(t, 0)
}

function ctx_holds(ctx: Context, sub: RbTree) -> int32 {
    match ctx {
        Context::Top => rb_has_parent(sub, 0),
        Context::Left(identity, grandparent, color, sibling_model, up_model) =>
            rb_has_parent(sub, identity),
        Context::Right(identity, grandparent, color, sibling_model, up_model) =>
            rb_has_parent(sub, identity),
    }
}

function ctx_identity(ctx: Context) -> struct rb_node* {
    match ctx {
        Context::Top => 0,
        Context::Left(identity, grandparent, color, sibling_model, up_model) => identity,
        Context::Right(identity, grandparent, color, sibling_model, up_model) => identity,
    }
}


theorem ctx_node_is_identity(ctx: Context, p: struct rb_node*) {
    requires ctx_node_is(ctx, p) == 1;
    ensures ctx_identity(ctx) == p by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(ctx_identity(Context::Top));
                rewrite(ctx_identity(Context::Top), 0);
                reveal(ctx_node_is(Context::Top, p));
                have (if p == 0 { 1 } else { 0 }) == 1 by {
                    rewrite(if p == 0 { 1 } else { 0 }, ctx_node_is(Context::Top, p));
                    close();
                }
                have p == 0 by {
                    if p == 0 {
                        close();
                    } else {
                        have (if p == 0 { 1 } else { 0 }) != 1 by {
                            have (if p == 0 { 1 } else { 0 }) == 0 by close();
                            rewrite((if p == 0 { 1 } else { 0 }), 0);
                            close();
                        }
                        close();
                    }
                }
                close();
            },
            Context::Left(identity, grandparent, color, sibling, up) => {
                reveal(ctx_identity(Context::Left(identity, grandparent, color, sibling, up)));
                rewrite(ctx_identity(Context::Left(identity, grandparent, color, sibling, up)), identity);
                reveal(ctx_node_is(Context::Left(identity, grandparent, color, sibling, up), p));
                have (if p == identity { 1 } else { 0 }) == 1 by {
                    rewrite(if p == identity { 1 } else { 0 }, ctx_node_is(Context::Left(identity, grandparent, color, sibling, up), p));
                    close();
                }
                have p == identity by {
                    if p == identity {
                        close();
                    } else {
                        have (if p == identity { 1 } else { 0 }) != 1 by {
                            have (if p == identity { 1 } else { 0 }) == 0 by close();
                            rewrite((if p == identity { 1 } else { 0 }), 0);
                            close();
                        }
                        close();
                    }
                }
                close();
            },
            Context::Right(identity, grandparent, color, sibling, up) => {
                reveal(ctx_identity(Context::Right(identity, grandparent, color, sibling, up)));
                rewrite(ctx_identity(Context::Right(identity, grandparent, color, sibling, up)), identity);
                reveal(ctx_node_is(Context::Right(identity, grandparent, color, sibling, up), p));
                have (if p == identity { 1 } else { 0 }) == 1 by {
                    rewrite(if p == identity { 1 } else { 0 }, ctx_node_is(Context::Right(identity, grandparent, color, sibling, up), p));
                    close();
                }
                have p == identity by {
                    if p == identity {
                        close();
                    } else {
                        have (if p == identity { 1 } else { 0 }) != 1 by {
                            have (if p == identity { 1 } else { 0 }) == 0 by close();
                            rewrite((if p == identity { 1 } else { 0 }), 0);
                            close();
                        }
                        close();
                    }
                }
                close();
            },
        }
    }
}
